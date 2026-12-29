// Generated from telorite::dispatching::event_ops::operations(). Do not edit by hand.
// Drift is caught by the event_ops tests.
export interface NormalizedEvent {
  readonly eventKind: string;
  readonly botId: string;
  readonly chatId: string;
  readonly topicId: string | null;
  readonly eventId: string;
  readonly messageId: number | null;
  readonly replyMessageId: number | null;
  readonly occurredAt: number;
  readonly receivedAt: number;
  readonly revision: number | null;
  readonly actor: string | null;
  readonly actorViaSenderChat: boolean;
  readonly target: string | null;
  readonly text: string | null;
  readonly caption: string | null;
  readonly reactionActors: string[];
}
export interface Interaction {
  readonly actor: string;
  readonly verb: string;
  readonly target: string;
}
// text.present v1 (Predicate) — event carries non-empty text
export declare function textPresent(e: NormalizedEvent): boolean;
// text.command v1 (Predicate) — trimmed, lowercased text is one of the given commands
export declare function textCommand(e: NormalizedEvent, oneOf: string[]): boolean;
// text.fold_contains v1 (Predicate) — NFKC-folded, letter-only text contains the folded needle
export declare function textFoldContains(e: NormalizedEvent, needle: string): boolean;
// topic.eq v1 (Predicate) — event topic id equals the given value
export declare function topicEq(e: NormalizedEvent, value: string): boolean;
// reply v1 (Predicate) — event is a reply to another message
export declare function replyPresent(e: NormalizedEvent): boolean;
// reply.other v1 (Predicate) — reply to a message by a different observable user
export declare function replyOther(e: NormalizedEvent): boolean;
// interaction v1 (Action) — new interaction plan element {actor, verb, target} for reply commands (not edits)
export declare function interaction(e: NormalizedEvent): Interaction | null;
