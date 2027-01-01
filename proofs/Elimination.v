(* Why light wins: the rule for one kingdom, taken from lucent2/kingdoms.py.

     dark (n+1) = min M (dark n + hit n) - answer n      (never below 0)

   "answer" is everything that removes dark: light's restoration plus turbulence.
   After IX binds dark, hit is 0, so any answer of 1 or more is enough.

   M is the most dark a kingdom can hold. Nothing is assumed about the hits
   except an upper bound, so dark may play as cleverly as it likes. *)

Require Import Arith Lia.

Section Kingdom.
  Variable M : nat.
  Variables hit answer : nat -> nat.
  Variable start : nat.
  Hypothesis start_ok : start <= M.

  Fixpoint dark (n : nat) : nat :=
    match n with
    | O => start
    | S m => Nat.min M (dark m + hit m) - answer m
    end.

  Lemma dark_bounded : forall n, dark n <= M.
  Proof. destruct n; simpl; lia. Qed.

  (* Once light's answer exceeds every hit, dark is gone within M ticks, for good. *)
  Theorem outgrown_then_eliminated : forall T,
    (forall n, T <= n -> hit n < answer n) ->
    forall n, T + M <= n -> dark n = 0.
  Proof.
    intros T H.
    assert (step : forall k, dark (T + k) <= M - k).
    { induction k.
      - rewrite Nat.add_0_r. pose proof (dark_bounded T). lia.
      - rewrite Nat.add_succ_r. simpl. pose proof (H (T + k) ltac:(lia)). lia. }
    intros n Hn. pose proof (step (n - T)).
    replace (T + (n - T)) with n in * by lia. lia.
  Qed.

  (* Stronger: once light can refill a whole kingdom in one tick, no hit of any
     size survives the tick. No bound on dark is needed. *)
  Theorem full_answer_wins : forall T,
    (forall n, T <= n -> M <= answer n) ->
    forall n, T <= n -> dark (S n) = 0.
  Proof. intros T H n Hn. simpl. pose proof (H n Hn). lia. Qed.

  (* The siege: if light is limited and the source always out-pushes it, that
     kingdom is never cleared. *)
  Theorem siege_never_ends :
    (forall n, answer n < hit n /\ answer n < M) ->
    forall n, 1 <= dark (S n).
  Proof. intros H n. simpl. pose proof (H n). lia. Qed.

  (* Memory is enough: light learns at least one unit per tick, hits stay below P. *)
  Theorem memory_guarantees_elimination : forall P,
    (forall n, hit n <= P) ->
    (forall n, n + 1 <= answer n) ->
    forall n, P + M <= n -> dark n = 0.
  Proof.
    intros P Hh Ha. apply outgrown_then_eliminated.
    intros n Hn. pose proof (Hh n). pose proof (Ha n). lia.
  Qed.
End Kingdom.

(* Why VIII always yields and always returns: anything that loses at least 1 per
   tick runs out within its starting amount. This covers VIII's reserve, and then
   the room left in its memory. *)
Theorem countdown_ends : forall (left loss : nat -> nat),
  (forall n, 1 <= loss n) ->
  (forall n, left (S n) = left n - loss n) ->
  forall n, left 0 <= n -> left n = 0.
Proof.
  intros left loss Hl Hs.
  assert (H : forall n, left n <= left 0 - n).
  { induction n; [lia |]. rewrite Hs. pose proof (Hl n). lia. }
  intros n Hn. pose proof (H n). lia.
Qed.

(* Without growing memory the guarantee fails: a fixed answer can lose forever. *)
Theorem fixed_answer_can_lose : forall M, 2 <= M ->
  exists hit answer : nat -> nat,
    (forall n, hit n <= 2) /\ (forall n, answer n = 1) /\
    forall n, 1 <= n -> 1 <= dark M hit answer 0 n.
Proof.
  intros M HM. exists (fun _ => 2), (fun _ => 1).
  split; [auto | split; [auto |]].
  intros n Hn. destruct n; [lia |]. simpl. lia.
Qed.

Print Assumptions memory_guarantees_elimination.
Print Assumptions full_answer_wins.
Print Assumptions siege_never_ends.
Print Assumptions countdown_ends.
Print Assumptions fixed_answer_can_lose.
