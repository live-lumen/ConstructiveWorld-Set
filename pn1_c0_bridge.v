(* ========================================================================= *)
(* Module   : pn1_c0_bridge                                                 *)
(* Mission. Bridge leaf between the nu-ary digit-word connector             *)
(*            (pn1_top_connector, list-nat statistics faces) and the C0     *)
(*            deterministic digit stream (digit_at over a NonBadicWitness): *)
(*            the stream is read out as a finite nat word (stream_word) and *)
(*            the connector statistics faces are instantiated on that word: *)
(*            digit-domain preservation, word value < base^length, per-run  *)
(*            length <= per-digit count, streamed digit/residue counting    *)
(*            identities, frequency-cap and modulus-face inheritance, and   *)
(*            the alphabet-size base lock nu_pn1 mu_std >= 2 as NleS face.  *)
(* Dependencies. Stdlib Arith, Lia, List, NArith, ZArith; C0_SetOrderQ      *)
(*            (NleS, booleq_refl), C0_DigitStream (QReal, NonBadicWitness,  *)
(*            digit_at, digit_at_range), pn1_top_connector (digit_count,    *)
(*            residue_count, digits_in_range, balanced_wordb, runs_pairs,   *)
(*            nu_pn1, run/freq/modulus bridge lemmas).                      *)
(* References. Interface-alignment volume (20261205), bridges B1a/B1b       *)
(*            (digit words), B2 (runs, one-way carrier form), B3 (frequency)*)
(*            B4 (modulus); direction restrictions recorded per statement.  *)
(*            pn0-native counting faces stay a registered enhancement.      *)
(* Constructivity. Definitions are Set-carried data, transparent (Defined); *)
(*            base_lock_ge2 is Defined as a data-carrying NleS face.  Faces *)
(*            follow the alignment-volume forms.  C0->list and list->N      *)
(*            bridges are one-way: reverse directions need construction     *)
(*            inverses for QReal/NonBadicWitness, absent from C0.  Zero     *)
(*            axioms, zero Admitted; Lia only in marked bookkeeping steps.  *)
(* Build. rocq c -native-compiler no -bytecode-compiler yes -q            *)
(*            -Q <sandbox> "" pn1_c0_bridge.v (after C0_SetOrderQ,          *)
(*            C0_DigitStream, pn1_top_connector in the same sandbox).       *)
(* ========================================================================= *)

From Stdlib Require Import Arith Lia List NArith ZArith.
Import ListNotations.

Require Import C0_SetOrderQ C0_DigitStream pn1_top_connector.

(* ---------------------------------------------------------------- *)
(* Section 1. Stream read-out and word value (definition faces)      *)
(* ---------------------------------------------------------------- *)

(* The first L digits of the deterministic base-b stream of x, read   *)
(* out as a finite nat word over the alphabet [0, b).                 *)
Definition stream_word (b : N) (x : QReal) (W : NonBadicWitness b x)
  (L : N) : list nat :=
  map (fun n => N.to_nat (digit_at b x W (N.of_nat n))) (seq 0 (N.to_nat L)).

(* Value of the word w read in base nu, most significant digit first. *)
Definition word_val (nu : nat) (w : list nat) : nat :=
  fold_left (fun acc d => acc * nu + d) w 0.

(* ---------------------------------------------------------------- *)
(* Section 2. Conversion helpers (auxiliary, Lia declared at sites)  *)
(* ---------------------------------------------------------------- *)

(* N-to-nat transport of strict order, used to lift digit_at_range    *)
(* from the N face to the nat word face.                              *)
Lemma N2nat_lt_mono : forall (a c : N), (a < c)%N -> (N.to_nat a < N.to_nat c)%nat.
Proof.
  intros a c Hlt.
  assert (Hz : (Z.of_nat (N.to_nat a) < Z.of_nat (N.to_nat c))%Z).
  { rewrite !N_nat_Z. apply (proj1 (N2Z.inj_lt a c)). exact Hlt. }
  apply Nat2Z.inj_lt. exact Hz.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 3. B1a: C0 stream -> nat word, digit domain preserved      *)
(* ---------------------------------------------------------------- *)

(* One-way (C0 -> list): every entry of the streamed word is a        *)
(* strict base-b digit.  The reverse direction (list -> C0 stream)    *)
(* is not declared: an arbitrary nat word is not the prefix of the    *)
(* stream of some QReal with a NonBadicWitness, and the C0 leaves     *)
(* provide no construction inverse for that pair.                    *)
Lemma stream_word_in_range :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N),
    digits_in_range (N.to_nat b) (stream_word b x W L) = true.
Proof.
  intros b x W L. unfold digits_in_range, stream_word.
  rewrite forallb_forall.
  intros y Hy. apply in_map_iff in Hy.
  destruct Hy as [m [Hm Hseq]]. subst y.
  apply Nat.ltb_lt. apply N2nat_lt_mono.
  apply N.ltb_lt.
  pose proof (digit_at_range b x W (N.of_nat m)) as Hdr.
  destruct Hdr. reflexivity.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 4. B1b: nat word -> word value < base ^ length            *)
(* ---------------------------------------------------------------- *)

(* Accumulator identity: scanning a word with base nu starting from   *)
(* acc multiplies the accumulated value by nu ^ (word length).        *)
(* (Auxiliary lemma; lia closes the bookkeeping arithmetic.)          *)
Lemma word_val_gen_eq : forall (nu : nat) (w : list nat) (acc : nat),
  fold_left (fun a d => a * nu + d) w acc =
  acc * nu ^ length w + word_val nu w.
Proof.
  intros nu w. induction w as [| x t IH]; intros acc.
  - unfold word_val. simpl. lia.
  - unfold word_val. simpl.
    rewrite (IH (acc * nu + x)). rewrite (IH x). lia.
Qed.

(* Accumulator bound: if every digit is a strict base-nu digit and    *)
(* the accumulator is below nu ^ k, the scan value stays below        *)
(* nu ^ (k + length w).  (Auxiliary lemma; lia appears in the         *)
(* bookkeeping step Hmid and its supporting asserts.)                 *)
Lemma word_val_acc_lt : forall (nu : nat) (w : list nat) (acc k : nat),
  (forall y, In y w -> Nat.ltb y nu = true) ->
  Nat.ltb acc (nu ^ k) = true ->
  Nat.ltb (fold_left (fun a d => a * nu + d) w acc)
          (nu ^ (k + length w)) = true.
Proof.
  intros nu w. induction w as [| x t IH]; intros acc k Hd Hk.
  - simpl. rewrite Nat.add_0_r. exact Hk.
  - simpl.
    assert (Hx : Nat.ltb x nu = true) by (apply Hd; left; reflexivity).
    apply Nat.ltb_lt in Hx. apply Nat.ltb_lt in Hk.
    assert (Hdt : forall y, In y t -> Nat.ltb y nu = true).
    { intros y Hy. apply Hd. right. exact Hy. }
    assert (Hmid : acc * nu + x < nu ^ (S k)).
    { rewrite Nat.pow_succ_r'.
      assert (Hle : S acc <= nu ^ k) by lia.
      assert (H1 : S acc * nu <= nu ^ k * nu)
        by (apply Nat.mul_le_mono_r; exact Hle).
      rewrite Nat.mul_succ_l in H1.
      rewrite (Nat.mul_comm (nu ^ k) nu) in H1.
      lia. }
    assert (Hrest : Nat.ltb (fold_left (fun a d => a * nu + d) t (acc * nu + x))
                            (nu ^ (S k + length t)) = true).
    { apply (IH (acc * nu + x) (S k) Hdt).
      apply Nat.ltb_lt. exact Hmid. }
    rewrite Nat.add_succ_comm in Hrest.
    apply Nat.ltb_lt in Hrest.
    apply Nat.ltb_lt.
    exact Hrest.
Qed.

(* One-way (list -> N): a word over [0, nu) read in base nu is        *)
(* strictly below nu ^ (word length).  The reverse direction (an N    *)
(* value decomposes into its unique base-nu digit list) would need a  *)
(* division/expansion machine absent from the C0 leaves, so it is not *)
(* declared here.  Anchor: the C0 block-value face word_at /          *)
(* word_at_iff_orbit_interval reads the same window semantically.     *)
Lemma word_val_lt_pow : forall (nu : nat) (w : list nat),
  digits_in_range nu w = true -> Nat.ltb (word_val nu w) (nu ^ length w) = true.
Proof.
  intros nu w Hr.
  unfold digits_in_range in Hr. rewrite forallb_forall in Hr.
  unfold word_val.
  replace (nu ^ length w) with (nu ^ (0 + length w))
    by (rewrite Nat.add_0_l; reflexivity).
  assert (Hb : Nat.ltb (fold_left (fun a d => a * nu + d) w 0)
                       (nu ^ (0 + length w)) = true)
    by (apply (word_val_acc_lt nu w 0 0 Hr); reflexivity).
  exact Hb.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 5. B2: runs face, one-way carrier form                     *)
(* ---------------------------------------------------------------- *)

(* One-way carrier bridge: the run face is stated on the streamed     *)
(* nat word, where the upstream run machinery applies verbatim.  The  *)
(* C0 leaves expose no native run machine (alignment-volume face-2    *)
(* census: zero run names), so no reverse direction is declared; a    *)
(* C0-native run face stays a registered future work item.            *)
Lemma stream_run_pair_le_count :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) (d j : nat),
    In (d, j) (runs_pairs (stream_word b x W L)) ->
    j <= digit_count (stream_word b x W L) d.
Proof.
  intros b x W L d j Hin.
  exact (run_pair_le_count (stream_word b x W L) d j Hin).
Qed.

(* ---------------------------------------------------------------- *)
(* Section 6. B3 and B4: streamed counting identities                *)
(* ---------------------------------------------------------------- *)

(* Commutation of filter with map: filtering the image of a word by  *)
(* a predicate equals the image of the filtered index list.          *)
Lemma filter_map_comm :
  forall (g : nat -> nat) (p : nat -> bool) (l : list nat),
    filter p (map g l) = map g (filter (fun n => p (g n)) l).
Proof.
  intros g p l. induction l as [| x t IH]; simpl.
  - reflexivity.
  - destruct (p (g x)); simpl.
    + rewrite IH. reflexivity.
    + exact IH.
Qed.

(* Counting through the stream read-out is pointwise counting on the *)
(* position list (auxiliary lemma).                                  *)
Lemma digit_count_map_eq :
  forall (g : nat -> nat) (l : list nat) (d : nat),
    digit_count (map g l) d =
    length (filter (fun n => Nat.eqb (g n) d) l).
Proof.
  intros g l d. unfold digit_count.
  rewrite filter_map_comm, length_map. reflexivity.
Qed.

(* Residue-class counting through the stream read-out is pointwise   *)
(* residue filtering on the position list (auxiliary lemma).         *)
Lemma residue_count_map_eq :
  forall (g : nat -> nat) (nu : nat) (l : list nat) (r : nat),
    residue_count nu (map g l) r =
    length (filter (fun n => Nat.eqb (Nat.modulo (g n) nu) r) l).
Proof.
  intros g nu l r. unfold residue_count.
  rewrite filter_map_comm, length_map. reflexivity.
Qed.

(* A digit strictly outside the alphabet never occurs in an in-range *)
(* word (auxiliary lemma; lia closes the digit comparison).          *)
Lemma digit_count_out_of_range : forall (nu d : nat) (w : list nat),
  nu <= d -> (forall y, In y w -> Nat.ltb y nu = true) -> digit_count w d = 0.
Proof.
  intros nu d w Hle Hd. induction w as [| x t IH].
  - reflexivity.
  - assert (Hx : x < nu) by (apply Nat.ltb_lt; apply Hd; left; reflexivity).
    assert (Hne : Nat.eqb x d = false) by (apply Nat.eqb_neq; lia).
    rewrite digit_count_cons, Hne.
    exact (IH (fun y Hy => Hd y (or_intror Hy))).
Qed.

(* B3: streamed digit-count identity.  Counting digit d on the       *)
(* streamed word equals counting d among the per-position digits of  *)
(* the stream.  One-way (statistics close on our list face): the C0  *)
(* leaves expose no native counting canonical (face-3 census), so    *)
(* the pn0-native counterpart stays a registered future enhancement. *)
Lemma stream_digit_count_eq :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) (d : nat),
    digit_count (stream_word b x W L) d =
    length (filter (fun n => Nat.eqb (N.to_nat (digit_at b x W (N.of_nat n))) d)
                   (seq 0 (N.to_nat L))).
Proof.
  intros b x W L d. unfold stream_word.
  rewrite digit_count_map_eq. reflexivity.
Qed.

(* B3 companion (cap inheritance): under the balance premise the     *)
(* streamed word satisfies the per-digit product-form cap.  Within   *)
(* the alphabet this is the upstream freq_face_cap verbatim; outside *)
(* the alphabet the streamed word has no occurrences, so the cap     *)
(* holds with a zero count (lia only in the bookkeeping assert).      *)
Lemma stream_freq_cap :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) (Cb d : nat),
    digits_in_range (N.to_nat b) (stream_word b x W L) = true ->
    balanced_wordb (N.to_nat b) Cb (stream_word b x W L) = true ->
    digit_count (stream_word b x W L) d * (N.to_nat b - 1) <=
    (N.to_nat b - 2) * length (stream_word b x W L) + Cb.
Proof.
  intros b x W L Cb d Hr Hb.
  destruct (Nat.ltb d (N.to_nat b)) eqn:Ed.
  - exact (freq_face_cap (N.to_nat b) Cb (stream_word b x W L) d Hb Ed).
  - apply Nat.ltb_nlt in Ed.
    assert (Hge : N.to_nat b <= d) by lia.
    assert (Hc0 : digit_count (stream_word b x W L) d = 0).
    { apply (digit_count_out_of_range (N.to_nat b) d (stream_word b x W L)).
      - exact Hge.
      - unfold digits_in_range in Hr. rewrite forallb_forall in Hr.
        intros y Hy. apply Hr. exact Hy. }
    rewrite Hc0, Nat.mul_0_l. apply Nat.le_0_l.
Qed.

(* B4: streamed residue-class identity.  One-way, same registration  *)
(* as B3 (C0-side residue-count canonical absent; pn0 enhancement).  *)
Lemma stream_residue_count_eq :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) (r : nat),
    residue_count (N.to_nat b) (stream_word b x W L) r =
    length (filter
      (fun n => Nat.eqb (Nat.modulo (N.to_nat (digit_at b x W (N.of_nat n)))
                                    (N.to_nat b)) r)
      (seq 0 (N.to_nat L))).
Proof.
  intros b x W L r. unfold stream_word.
  rewrite residue_count_map_eq. reflexivity.
Qed.

(* B4 companion (modulus-face inheritance): the upstream modulus     *)
(* bridge instantiated at the streamed word.                         *)
Lemma stream_modulus_bridge :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (L : N) (d : nat),
    digit_count (stream_word b x W L) d <=
    residue_count (N.to_nat b) (stream_word b x W L)
                  (Nat.modulo d (N.to_nat b)).
Proof.
  intros b x W L d.
  exact (modulus_face_bridge (N.to_nat b) (stream_word b x W L) d).
Qed.

(* ---------------------------------------------------------------- *)
(* Section 7. Alphabet-size base lock (connector <-> C0 carrier)     *)
(* ---------------------------------------------------------------- *)

(* The connector alphabet nu_pn1 mu_std, transported to N, satisfies *)
(* the same >=2 base lock that the C0 NonBadicWitness record demands *)
(* (nbw_base_ge2 : NleS 2 b).  The premise 2 <= mu_std mirrors the   *)
(* upstream sentinel nu_pn1_sentinel: for mu_std < 2 the alphabet    *)
(* nu_pn1 mu_std = mu_std + 1 can be 1, below any admissible base,   *)
(* so the lock is stated with the sentinel premise (honest interface,*)
(* premise registered at the statement face).                        *)
Lemma base_lock_ge2 :
  forall mu_std : nat,
    2 <= mu_std -> NleS 2%N (N.of_nat (nu_pn1 mu_std)).
Proof.
  intros mu_std Hmu.
  assert (HN : (2 <= N.of_nat (nu_pn1 mu_std))%N).
  { apply N2Z.inj_le.
    assert (Hnat : 2 <= nu_pn1 mu_std)
      by (pose proof (nu_pn1_sentinel mu_std Hmu) as Hs; lia).
    pose proof (Znat.inj_le 2 (nu_pn1 mu_std) Hnat) as Hz.
    pose proof (nat_N_Z (nu_pn1 mu_std)) as Heq.
    rewrite Heq. exact Hz. }
  unfold NleS. destruct (N.leb 2%N (N.of_nat (nu_pn1 mu_std))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.leb_le in HN. rewrite HN in E. discriminate E.
Defined.
