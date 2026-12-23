from collections import Counter
from pathlib import Path
import re


fields = r"(?:id|seq|status|on_exit|phase|body|stream|exit|exited_at|managed|removed|records)"
sites = re.compile(rf"""
    \b(?:fn|struct)\s+(?P<owner>\w+)
  | \b(?:Registry\s*::\s*new|park\s*::\s*load|read_output|send_replace|send_modify|send_if_modified)\b
  | (?:\.|::)\s*(?:prepare|restore|terminal|blank|register|edit_metadata
                  |remove_now|remove_after_grace|retire|emit|emit_session|emit_all
                  |publish|publish_with|publish_summary|change|changes|drain|slot_mut|select(?!\s*!)|observe
                  |ack|set_policy|resize_to|remove_attachment|insert_entry
                  |to_proto|take_events|add_marker|flush_effects|apply_status_report
                  |announce|drop_transient_records|apply_report)\b
  | (?:\.(?=\s*\w+\s*\()|::)\s*(?:end|ended|output|create|run|remove)\b
  | \b(?:exit_publication|park_lock|launches|publishing)\b
  | \.\s*(?:issued|published|floor)\b
  | \bNumbered\b
  | \b(?:FrameType\s*::\s*Event|Event\s*::\s*\w+|Session(?:Created|Changed|Exited|Removed))\b
  | \bStatus\s*::\s*(?:Running|Restored|Exited)\b
  | \bMarkerKind\s*::\s*Exited\b
  | \bEntry\s*::\s*(?:Command|Standalone)\b
  | \bterminal\s*\.\s*take\b
  | \bevents\b(?:\s*\.\s*\w+|\s*=(?!=)|:(?!:))?
  | \.\s*(?:sessions|retained|subscribers)\b(?:\s*\.\s*\w+)?
  | \.\s*records\s*\.\s*(?:apply|drop_transient|ack)\b
  | \b(?:exited_at|managed|removed|on_exit)\s*:(?!:)
  | \.\s*{fields}\b(?:\s*[-+]?=(?!=)|\s*\.\s*(?:take|replace|as_mut|insert|get_or_insert)\b)
  | &mut\s+\w+\s*\.\s*{fields}\b
""", re.X)

reviewed = {
    "server/src/registry.rs": {
        "<module>": "Numbered",
        "Registry": "launches",
        "prepare": "launches",
        "is_stopping": "launches",
        "park_if": "park_lock park_lock park_lock",
        "terminal": ".sessions.get ::terminal on_exit: ::blank",
        "cursor": ".retained.front",
        "new": "launches .create .create park::load .restore .sessions Status::Running",
        "sessions": ".sessions.values ::terminal",
        "restore": "on_exit: exited_at: ::blank .to_proto .sessions.insert Entry::Standalone .emit "
                   "Event::ProgramStatusRemoved",
        "park_locked": "::remove",
        "stop": "launches launches park_lock park_lock park_lock .sessions ::remove .sessions",
        "get": ".terminal",
        "subscribe": ".sessions .retained.iter .subscribers.push",
        "page_of": ".sessions.range_mut .slot_mut .to_proto .issued .observe",
        "emit": "Event::SessionChanged .terminal .publish",
        "emit_all": "events: events .emit",
        "emit_session": "events: .emit_all events .emit Event::SessionChanged",
        "create": ".prepare ::create .terminal .register ::publish .ended",
        "register": ".to_proto .insert_entry Entry::Standalone",
        "ended": "publishing exit_publication .end events= .drain Event::SessionExited events.publish "
                 "publishing launches ::remove .remove_after_grace",
        "edit_metadata": "Status::Running events= .changes events.change events.publish_with",
        "remove_after_grace": "launches .remove_now",
        "remove": "launches exit_publication Status::Running .removed= .remove_now .remove_after_grace",
        "remove_now": "launches park_lock .retire .removed= ::remove .emit Event::SessionRemoved",
        "read_output": "events= .output .drain events.publish",
        "park_when_due": "Status::Running",
        "stopping_during_an_accepted_edit_still_saves_it":
            "launches Registry::new .create on_exit: .edit_metadata park::load",
        "observe": ".published .floor",
        "select": ".published .published .floor .published .floor .observe",
        "publish_summary": "Event::SessionChanged Event::SessionExited .sessions.get_mut ::slot_mut .select "
                           "Event::SessionChanged .publish",
        "insert_entry": ".sessions.insert .publish Event::SessionCreated",
        "publish": ".seq+= FrameType::Event Numbered .subscribers.retain .retained.push_back .retained.len "
                   "events .retained.pop_front",
        "test_registry": "Registry::new",
        "metadata_reply_keeps_its_capture_when_a_page_replaces_the_publication":
            ".create .edit_metadata .to_proto .to_proto .changes .sessions .publish Event::SessionChanged",
        "a_claim_overtakes_an_older_summary_and_repeating_it_is_silent":
            ".create .to_proto .changes .issued .issued .publish Event::SessionChanged",
        "pages_and_newer_offers_keep_delayed_changes_current":
            ".create .to_proto .changes .publish .output .publish .publish .publish Event::SessionCreated "
            "Event::SessionChanged .sessions.get_mut .slot_mut .floor",
        "close_drains_pending_errors_before_the_event_and_only_removal_skips_the_change":
            ".create Event::AttachmentClosed Event::SessionChanged Event::SessionChanged .issued "
            ".sessions.get_mut .slot_mut .published .floor",
    },
    "server/src/registry/runner.rs": {
        "<module>": "read_output",
        "run": ".prepare ::create .terminal .managed= .to_proto .insert_entry Entry::Command ::publish "
               "send_replace .ended .retire",
        "retire": "Entry::Command .sessions.get_mut terminal.take .sessions.remove .terminal",
        "stop_command": "Entry::Command .sessions.get",
        "wait_for_commands": ".sessions.values Entry::Command Entry::Standalone",
        "follow": ".sessions.get Entry::Command",
        "wait": "read_output",
    },
    "server/src/session.rs": {
        "Session": "exit_publication park_lock managed: on_exit: exited_at: events: removed:",
        "blank": "exit_publication park_lock managed: on_exit: exited_at: events: removed:",
        "status": "Status::Exited Status::Running Status::Restored",
        "live_mut": "&mutself.body",
        "to_proto": "on_exit: exited_at: ::to_proto",
        "take_events": "events",
        "output": "&mutself.body .flush_effects",
        "flush_effects": "&mutself.body .apply_status_report Event::CommandStarted Event::CommandEnded "
                         "Event::Bell Event::Notification Event::Progress events.push .announce",
        "apply_status_report": ".records.apply events.push Event::ProgramStatusChanged "
                               "events.push Event::ProgramStatusRemoved",
        "prompt_started": "&mutself.body .drop_transient_records",
        "announce": ".to_proto events.push Event::SessionChanged",
        "drop_transient_records": ".records.drop_transient events.push Event::ProgramStatusRemoved",
        "ack": ".records.ack events.push Event::ProgramStatusChanged .announce",
        "apply_report": "&mutself.body .resize_to",
        "set_policy": ".resize_to",
        "remove_attachment": ".resize_to",
        "resize_to": "&mutself.body .add_marker .flush_effects",
        "set_profile": "&mutself.body",
        "end": ".exited_at= .exit= .flush_effects .add_marker MarkerKind::Exited .drop_transient_records "
               ".to_proto",
        "report_viewport": ".apply_report .to_proto events= .changes events.publish events= .apply_report .to_proto .changes events.publish",
        "Drain": "events:",
        "change": "Event::SessionChanged",
        "publish": ".publish_with",
        "publish_with": "events Event::SessionChanged .publish_summary .emit .publish_summary",
        "changes": ".drain Event::SessionChanged",
        "drain": "events= .take_events .issued events Event::SessionChanged .issued events",
        "park_file": ".to_proto",
    },
    "server/src/attach.rs": {
        "open": "events= Event::AttachmentOpened events.push .apply_report .to_proto .changes events.publish "
                ".run",
        "run": "events .remove_attachment Status::Running .to_proto .changes events.publish_with .emit "
               "Event::AttachmentClosed",
        "pull": "Status::Running MarkerKind::Exited",
        "resume_session": ".to_proto",
        "bootstrap": ".to_proto .to_proto",
    },
    "server/src/control.rs": {
        "finish": ".remove",
        "dispatch": ".run .create .to_proto .remove",
        "cancel": ".remove",
        "send": "::run",
        "wait": "::run",
        "ack": ".edit_metadata .ack",
        "label": ".edit_metadata .to_proto",
        "resize": ".set_policy .apply_report .to_proto events= .changes events.publish",
    },
    "server/src/connection.rs": {
        "end": ".end",
        "open": ".remove .end",
        "viewport": ".end .end",
        "a_failed_reply_disconnects_an_idle_viewer": "Registry::new .create Event::AttachmentClosed Status::Running",
    },
    "server/src/cache.rs": {"get": ".remove"},
    "server/src/commands.rs": {"apply": ".exit="},
    "server/src/lib.rs": {"bind_unix": ".create"},
    "server/src/park.rs": {"write": ".create .create"},
    "server/src/pty.rs": {
        "register": "::register",
        "shutdown_waits_for_an_admitted_command_to_register": "Registry::new .run .run",
    },
    "server/src/read.rs": {
        "record": ".run",
        "tail": ".run",
        "run": ".emit",
        "interrupt": ".emit",
        "ground": ".emit .emit .emit .emit .emit .emit",
        "filter": ".run",
        "the_filter_keeps_text_and_drops_sequences_and_controls": ".run",
        "tail_offsets_and_json_limits_are_independent_of_the_ring_split": ".run",
        "the_filter_stops_at_boundaries": ".run .run",
        "pages_commit_only_the_text_before_the_returned_cursor": ".run .run .run",
        "a_sequence_can_hide_the_cr_from_the_next_page": ".run .run .run",
        "only_the_last_cr_waits_for_more_text": ".run",
        "tail_pages_reassemble_across_control_sequences": "::select .run",
        "fit_json": ".drain",
    },
    "server/src/records.rs": {
        "apply": ".remove .remove",
        "drop_transient": ".remove",
        "done_and_error_stay_unseen_until_acked_or_replaced": ".ack .ack .ack",
        "attention_is_the_most_urgent_unseen_record": ".ack .ack",
    },
    "server/src/stream.rs": {
        "ring_drops_oldest_bytes_and_markers": ".add_marker",
        "oversized_appends_keep_suffix_and_lifetime_offsets": ".add_marker .add_marker",
        "append": ".drain",
    },
    "server/src/stream/retention.rs": {
        "check_history": "Event::Output Event::Resize .add_marker",
        "visit": "Event::Resize Event::Output Event::Output Event::Output",
        "arbitrary_histories": "Event::Resize Event::Output",
    },
    "server/src/wait.rs": {
        "find": ".end",
        "output_arriving_during_a_search_belongs_to_the_next_observation":
            "Registry::new .create .output .observe .output .apply_report",
        "drop_front": ".drain",
        "run": ".observe",
    },
    "clankermux/src/attach.rs": {
        "apply": "Status::Restored Status::Exited",
        "attached": "Status::Running",
        "next": ".ended",
        "keys": ".drain",
    },
    "clankermux/src/main.rs": {
        "Cli": "events events",
        "following_pages": ".sessions",
        "serve": "Registry::new",
        "dispatch": "::run events",
        "create": "on_exit: ::run",
        "events": "events= events .sessions events events.recv .ended",
    },
}


def inventory():
    for crate in ("server", "clankermux"):
        root = Path("crates") / crate / "src"
        if not root.is_dir():
            raise SystemExit(f"Cannot find {root}; run from the repository root")
        for path in sorted(root.rglob("*.rs")):
            owner = "<module>"
            for site in sites.finditer(path.read_text()):
                if site["owner"]:
                    owner = site["owner"]
                else:
                    yield path, owner, "".join(site.group().split())


expected = Counter(
    (Path("crates") / file, owner, token)
    for file, owners in reviewed.items()
    for owner, tokens in owners.items()
    for token in tokens.split()
)
actual = Counter(inventory())
if actual != expected:
    changes = []
    for key in sorted(expected.keys() | actual.keys()):
        if expected[key] != actual[key]:
            path, owner, token = key
            changes.append(f"{path} near {owner}: {token} expected {expected[key]}, found {actual[key]}")
    raise SystemExit("Review the daemon exit producers before extraction:\n" + "\n".join(changes))
