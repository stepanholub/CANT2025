import CANT2025.MultiperiodicMathlib

-- ########################################
-- # Fine-Wilf words

open List Finset

#check pmin

def takelen (n : ℕ) (w : List ℕ) := take n (w ++ (drop w.length (range n)))

@[simp]
lemma takelen_len (n : ℕ) (w : List ℕ) : (takelen n w).length = n := by
   simp_all [takelen]; exact le_add_tsub

@[simp]
lemma takelen_short (n : ℕ) (w : List ℕ) (short : w.length ≤ n) :
    takelen n w = w ++ (drop w.length (range n)) := by
  simp_all[takelen]

def prepend (n : ℕ) (w : List ℕ) := takelen n w ++ w

lemma prepend_len (n : ℕ) (w : List ℕ) : (prepend n w).length = w.length + n := by
   simp_all [takelen,prepend]; omega

def GFW (P : Finset ℕ) (k : ℕ) : List ℕ :=
 if P.pmin = 0 then []
 else
   if k ≤ P.pmin then range k
    else prepend (pmin P) (GFW (reduced P) (k-pmin P))

lemma GFW_length (P : Finset ℕ) (k : ℕ) (not_triv : pmin P ≠ 0) : length (GFW P k) = k := by
  by_cases short : k ≤ pmin P
  · rw [GFW, if_neg not_triv, if_pos short]; simp
  · have not_triv' := fun x ↦ not_triv ((reduced_triv_iff).mpr x)
    have len := GFW_length (reduced P) (k - pmin P) not_triv'
    rw [GFW, if_neg not_triv, if_neg short, prepend_len]; omega

def FWword (P : Finset ℕ) : List ℕ := GFW P (FWlength P)

@[simp]
lemma nemp_pos_len (w : List α) (nemp : w ≠ []) : w.length ≠ 0 := by
  intro zero; apply nemp; exact length_eq_zero_iff.mp zero

lemma prefix_take_of_len_le {α} (w : List α) (m : ℕ) (u : List α) (len : w.length ≤ m) :
  w <+: take m (w ++ u) := by
   have t := @take_length_add_append α w u (m-w.length)
   simp_all

lemma prefix_extend {α} (u v w : List α) (pref : u <+: v) : u <+: v ++ w := by
  let ⟨t, eq⟩ := pref; rw[eq.symm]; simp

lemma period_prepend (w : List ℕ) (m : ℕ) (per : w.HasPeriod m) : (prepend m w).HasPeriod m := by
  rw [HasPeriod, prepend, takelen]; rw[HasPeriod] at per
  cases le_total w.length m with
  | inl short =>
    simp_all[prefix_extend, prefix_take_of_len_le]
  | inr long =>
    simp_all[take_append_of_le_length long]

theorem takelen_take_add (m k : Nat) (w : List ℕ) :
  takelen m w ++ take k w = take (m + k) (prepend m w) := by
    rw[take_add, prepend]; simp_all


/- --one implication would be used in periods_prepend
 lemma periodicity_lemma_step (u v w : List α) :
 (u++w <+: u ++ (u++w) ∧ u++w <+: (u++v) ++ (u++w)) ↔ w <+: u ++ w ∧ w <+: v ++ w := by
   simp[prefix_append_right_inj u]; intro pref_u
   apply Iff.intro
   · intro pref_uv
     let ⟨s,eq⟩ := pref_u; rw[← eq, ← append_assoc] at pref_uv
     exact (isPrefix_append_of_length (by simp)).mp pref_uv
   · intro pref_v
     let ⟨t, ht⟩ := pref_u; rewrite[← ht, ← append_assoc]
     let ⟨t, ht⟩ := pref_v; rewrite[← ht]; simp
-/

lemma periods_prepend (w : List ℕ) (m k : ℕ) (per1 : w.HasPeriod m) (per2 : w.HasPeriod k) :
  (prepend m w).HasPeriod  (m + k) := by
   have per1': (prepend m w).HasPeriod  m := period_prepend w m per1; clear per1
   rw[HasPeriod,←takelen_take_add,prepend]; rw[HasPeriod] at per1'
   rw[HasPeriod] at per2;
   have per3 : w <+: takelen m w ++ w := by
    simp_all[prepend]
   rw [append_assoc, prefix_append_right_inj]
   let ⟨t, ht⟩ := per3; rewrite[← ht, ← append_assoc]
   let ⟨t, ht⟩ := per2; rewrite[← ht]; simp

lemma periods_prepend_periods (w : List ℕ) (red_pers : ∀ q ∈ reduced P, w.HasPeriod q) :
  (∀ p ∈ P, (prepend (pmin P) w).HasPeriod p) := by
  intro p mem'
  by_cases p_pos: p = 0
  · aesop
  · -- have pmem := (mem_singdiff).mp mem'
    have pos : pmin P ≠ 0 := by intro zero; exact p_pos (pmin_zero_iff.mp zero p mem')
    -- by exact mem_pmin_pos mem'
    -- let Q := reduced P; let m := pmin P
    have Q_mem : pmin P ∈ reduced P := pos_min_reduced_mem pos
    by_cases min_per : p = (pmin P)
    · simp_all[period_prepend w (pmin P) (red_pers (pmin P) Q_mem)]
    · have p_ge: pmin P ≤ p := by exact pmin_min p mem' p_pos
      have p_split: (pmin P) + (p - (pmin P)) = p := by omega
      refine (p_split ▸ (periods_prepend w (pmin P) (p - (pmin P)))) ?per1 ?per2
      · exact red_pers (pmin P) Q_mem
      · have pm_pos: p - (pmin P) ≠ 0 := by omega
        have p_gt: (pmin P) < p := by omega
        have diff_mem: p - (pmin P) ∈ (reduced P) := by
          simp [reduced, redper]; apply Exists.intro p; aesop
        exact red_pers (p - (pmin P)) diff_mem

lemma GFW_all_periods (P : Finset ℕ) (k p : ℕ) (per : p ∈ P) :
  (GFW P k).HasPeriod  p := by
    by_cases p_pos : p = 0
    · aesop
    · let m := pmin P; let Q := reduced P;
      --have pmem := mem_singdiff.mp per
      have m_pos : m ≠ 0 := by intro zero; exact p_pos (pmin_zero_iff.mp zero p per)
      cases (le_or_gt k m) with
      | inl short =>
        have k_le_p: k ≤ p := Nat.le_trans short (pmin_min p per p_pos)
        rw[HasPeriod, GFW]
        simp_all[m]
      | inr not_short =>
        have reduced_pers (q : ℕ) (qmem : q ∈ reduced P) : (GFW Q (k-m)).HasPeriod q := by
          refine GFW_all_periods Q (k - m) q ?_
          simp_all[Q]
        have not_le: ¬ k ≤ m := by omega
        have gfw : GFW P k = prepend m (GFW Q (k-m)) := by
            rw [GFW]
            simp[m, not_le, m_pos, Q]
        exact (gfw ▸ (periods_prepend_periods (GFW Q (k - m)) reduced_pers)) p per

--EXTRA
lemma period_pref_drop (per : w.HasPeriod p) : drop p w <+: w := by
  rw [HasPeriod] at per
  have : take p w ++ drop p w <+: take p w ++ w := by
     rw[take_append_drop]; exact per
  exact (prefix_append_right_inj (take p w)).mp this


lemma GFW_prefix (ne_zero : pmin P ≠ 0) (lt_k : pmin P < k) :
  GFW (reduced P) (k - pmin P) <+: GFW P k := by
    have gfw : GFW P k = prepend (pmin P) (GFW (reduced P) (k - pmin P)) := by
      rw[GFW, if_neg ne_zero, if_neg]; simp_all
    have drop: drop (pmin P) (GFW P k) = GFW (reduced P) (k - pmin P) := by
      rw[prepend] at gfw; rw[gfw]; apply List.drop_left'
      exact takelen_len (pmin P) (GFW (reduced P) (k - pmin P))
    have per : (GFW P k).HasPeriod  (pmin P) := by
     exact GFW_all_periods _ _ _ (pos_pmin_mem ne_zero)
    have := period_pref_drop per
    rwa[drop] at this

lemma GFW_alphabet (P : Finset ℕ) (k n : ℕ) (mem : n ∈ GFW P k) : n < k := by
  by_cases zero: pmin P = 0
  · simp[GFW, zero] at mem
  · -- cases' em (k ≤ pmin P) with short long
    by_cases short: k ≤ pmin P
    · simp[GFW, zero, short] at mem; exact mem
    · rw[GFW, if_neg zero, if_neg short] at mem
      rw[prepend, takelen, mem_append] at mem
      cases mem with -- in_take in_gfw
      | inl in_take =>
        apply mem_of_mem_take at in_take
        rw[mem_append] at in_take
        cases in_take with -- in_gfw in_range
        | inl in_gfw =>
          have ind := GFW_alphabet (reduced P) (k - pmin P) n in_gfw
          omega
        | inr in_range =>
          apply mem_of_mem_drop at in_range
          rw [List.mem_range] at in_range
          omega
      | inr in_gfw =>
        have ind := GFW_alphabet (reduced P) (k - pmin P) n in_gfw
        omega

/-
Characterization of new letters added when a word is prepended with its "prefix" longer
than the word itself (see `takelen` and `prepend`)
-/

lemma GFW_new_letters (k i : ℕ) (k_gt : pmin P < k)
  (i_in_gfw : i < (GFW P k).length) (i_new : (GFW (reduced P) (k - pmin P)).length ≤ i % (pmin P)) :
  (GFW P k)[i] = i ∧ i%(pmin P) = i := by
    let m:= pmin P; let w:= GFW P k; let w' := GFW (reduced P) (k - pmin P)
    change w'.length ≤ i%m at i_new;
    have m_pos : 0 < m := by
       by_contra zero; simp at zero
       have : GFW P k = [] := by rw[GFW, if_pos zero]
       simp_all only [length_nil, Nat.not_lt_zero]
    have m_ne_zero: pmin P ≠ 0 := by exact Nat.ne_zero_of_lt m_pos
    have i_lt_k : i < k := by
      simpa [GFW_length P k m_ne_zero] using i_in_gfw
    have w'_len: w'.length = k - m := GFW_length (reduced P) (k - pmin P)
      (reduced_nontriv_iff.mp m_ne_zero)
    have i_less_m : i < m := by
      by_contra le; simp at le
      have mod_eq_mod : i%m = (i-m)%m := by exact Nat.mod_eq_sub_mod le
      have minus_lt : i - m < k - m := Nat.sub_lt_sub_right le i_lt_k
      have mod_lt: i%m < k -m := by
        simpa[mod_eq_mod] using (Nat.mod_lt_of_lt minus_lt)
      have sed_contra : k - m ≤ i%m := by simpa[w'_len] using i_new
      exact (Nat.lt_le_asymm mod_lt) sed_contra

    have i_mod_m : i%m = i := by exact Nat.mod_eq_of_lt i_less_m
    rw[i_mod_m] at i_new

    have w_form: w = prepend m w' := by
      unfold w; rw[GFW, if_neg, if_neg]; all_goals omega

    have w_i: w[i]? = i := by
      exact calc
        w[i]? = (takelen m w' ++ w')[i]? := by  rw [w_form, prepend]
        _ = (takelen m w')[i]? := by
          refine List.getElem?_append_left ?_
          rw[takelen_len]; exact i_less_m
        _ =  (w' ++ drop w'.length (List.range m))[i]? := by
          rw[takelen_short m w']
          have : w'.length ≤ i%m := by omega
          omega
        _ = (drop w'.length (List.range m))[i - w'.length]? := by
          refine List.getElem?_append_right i_new
        _ = i := by
          simp_all[m]

    apply And.intro
    · exact (getElem_eq_iff i_in_gfw).mpr w_i
    · exact i_mod_m

lemma GFW_old_letters (k i : ℕ) (k_gt : pmin P < k)
  (i_in_gfw : i < (GFW P k).length) (i_old : i % (pmin P) < (GFW (reduced P) (k - pmin P)).length) :
  (GFW P k)[i] < k - pmin P := by
    let m:= pmin P; let w:= GFW P k; let w' := GFW (reduced P) (k - pmin P)
    change i%m < w'.length at i_old;
    have k_ne_zero: k ≠ 0 := by exact Nat.ne_zero_of_lt k_gt

    have m_pos : 0 < m := by
       by_contra zero; simp at zero
       have : GFW P k = [] := by rw[GFW, if_pos zero]
       simp_all only [length_nil, Nat.not_lt_zero]
    have m_ne_zero: pmin P ≠ 0 := by exact Nat.ne_zero_of_lt m_pos

    have m_mem: m ∈ P := by exact pos_pmin_mem m_ne_zero
    have per_m : w.HasPeriod m := GFW_all_periods P k m m_mem
    have mod_m : ∀ i < w.length, w[i]? = w[i % m]? := hasPeriod_iff_mod.mp per_m

    have w_form: w = prepend m w' := by
      unfold w; rw[GFW, if_neg, if_neg]; all_goals omega

    exact
      calc
        w[i] = w[i]? := by exact (getElem?_eq_getElem i_in_gfw).symm
        _ = w[i%m]? := by exact hasPeriod_mod m i w per_m i_in_gfw
        _ = (takelen m w' ++ w')[i%m]? := by rw [w_form, prepend]
        _ = (takelen m w')[i%m]? := by
                refine List.getElem?_append_left ?_
                rw[takelen_len];  exact Nat.mod_lt i m_pos
        _ = (take m w')[i%m]? := by
              rw[takelen, take_append]
              refine List.getElem?_append_left ?_
              have i_mod_lt : i%m < m := Nat.mod_lt i m_pos
              simp[i_old, i_mod_lt]
        _ = w'[i%m]? := by
              refine getElem?_take_of_lt ?_
              exact Nat.mod_lt i m_pos
        _ = w'[i%m] := by exact getElem?_eq_getElem i_old
        _ < k - m :=  by
              refine GFW_alphabet (reduced P) (k-m) w'[i%m] ?_
              unfold w'; exact getElem_mem i_old

theorem FW_length_correct (P : Finset ℕ) (ntriv : pmin P ≠ P.gcd id) :
  ¬ (GFW P (FWlength P)).HasPeriod (P.gcd id) := by
   let m:= pmin P; let d:= P.gcd id; let Q:= reduced P; let w:= GFW P (FWlength P)
   --have nemp: (P \ {0}).Nonempty := by exact nonepty_of_pmin_ne_gcd ntriv
   have m_pos: m ≠ 0 := by exact pmin_pos_of_pmin_ne_gcd ntriv
   have m_mem: m ∈ P := by exact pos_pmin_mem m_pos
--     have : pmin P ∈ P \ {0} := pmin_mem.mpr nemp; simp_all[m]
   -- m is not 1, otherwise it would be gcd
   have m_gt_1: 1 < m := by
      by_contra not_less
      have m_1: m = 1 := by omega
      have dvd : P.gcd id ∣ m := by exact gcd_dvd m_mem
      rw[m_1] at dvd
      have gcd_1: P.gcd id = 1 := by exact Nat.eq_one_of_dvd_one dvd
      unfold m at m_1; rw[m_1,gcd_1] at ntriv; exact ntriv rfl
   have Q_m_pos: pmin Q ≠ 0 := by exact reduced_nontriv_iff.mp m_pos
     -- reduced_triv_iff: takto přímočará věta je pro exact daleko
   have d_pos: d ≠ 0 := by intro zero; exact m_pos (pos_gcd_pos.mp zero)
   have d_le_m: d ≤ m := by
     refine (Nat.le_of_dvd ?_ (gcd_dvd m_mem)); omega


   have len_step: FWlength P = m + max (m-1) (FWlength Q) := by
      rw[FWlength]; aesop

   have len1: FWlength Q < FWlength P := by omega
   have len2: ¬ FWlength P ≤ m := by omega

   have fw_step: w = prepend m (GFW Q (FWlength P - m)) := by
     unfold w
     rw(config := {occs := .pos [1]})[GFW]
     rw[if_neg];
     · rw[if_neg]; exact len2;
     · exact m_pos
   by_cases optimal: m - 1 ≤ FWlength Q
   · intro d_per
     have fwlen: FWlength Q = FWlength P - m := by omega
     have nemp_step: GFW Q (FWlength Q) ≠ [] := by
       intro nil; rw[eq_nil_iff_length_eq_zero] at nil
       rw[GFW_length Q (FWlength Q) Q_m_pos] at nil
       omega
     rw[fwlen.symm] at fw_step
     have per_red: (GFW Q (FWlength Q)).HasPeriod (Q.gcd id) := by
       --- důležitý krok pro indukci
       unfold Q; rw[reduced_gcd]
       rw[prepend] at fw_step
       refine hasPeriod_factor_hasPeriod (takelen m (GFW Q (FWlength Q)))
          (GFW Q (FWlength Q)) [] d ?_
       rw[←fw_step, append_nil]; exact d_per
     have Q_triv: pmin Q = Q.gcd id := by
       by_contra Q_ntriv
       exact (FW_length_correct Q Q_ntriv) per_red
     have fw_Q_len: FWlength Q = d - 1 := by
        rw[FWlength]; simp[Q_triv, d]; rw[reduced_gcd]
     omega
   · have fw_len : FWlength P - m = m - 1 := by omega
     have len : (GFW Q (m-1)).length = m-1 := by exact GFW_length Q (m - 1) Q_m_pos
     have len_le : (GFW Q (m - 1)).length ≤ m := by
        simp[GFW_length Q (m - 1) Q_m_pos]
     have fw : w = GFW Q (m-1)++[m-1]++GFW Q (m-1) := by
        have sing: drop (m-1) (range m) = [m-1] := by
          simp[(Nat.succ_pred_eq_of_ne_zero m_pos) ▸ @List.range_succ (m-1)]
        simp only [prepend, fw_len,takelen_short m (GFW Q (m-1)) len_le, len, sing] at fw_step
        assumption

     -- we show that w has not period d by showing that its suffix [m-1]++GFW Q (m-1)
     have goal: ¬ ([m-1]++GFW Q (m-1)).HasPeriod d := by
       set u := [m-1]++GFW Q (m-1)
       have len_u : u.length = m := by
        unfold u; rw[length_append, GFW_length _ _ Q_m_pos]; simp; omega
       have d_less_u: d < u.length := by omega -- this is needed so that u[m-1] is a valid term
       have head: u[0] = m-1 := by exact rfl
       have ud_mem: u[d] ∈ GFW Q (m-1) := by
          have eq: u[d] = (GFW Q (m-1))[d-1] := by
            apply getElem_append_right; simp; omega
          rw[eq]
          exact getElem_mem _
       have ud_small: u[d] < m-1 := by exact GFW_alphabet Q (m - 1) u[d] ud_mem
       intro per
       rw[hasPeriod_iff_getElem?] at per
       have absurd: u[0] = u[d] := by
         have aux: 0 < u.length - d := by omega
         have triv: 0 < u.length := by omega
         simpa [triv, d_less_u] using per 0 aux -- explicitly adding inequalities does the trick
       omega  -- a bit invisible way to say "and this is the required contradiction"
     change ¬ w.HasPeriod d   -- rewriting the goal to more convenient form
     /- we now show the actual goal by showing that w.HasPeriod d contradict just
     proved auxiliar goal -/
     intro has_period; -- assume in Isabelle is more readable
     apply goal -- using the fact that negation is in fact implication
     refine hasPeriod_factor_hasPeriod (GFW Q (m - 1)) ([m - 1] ++ GFW Q (m - 1)) [] d ?_
     simpa [fw] using has_period
 termination_by P.sum id
 decreasing_by
    exact reduce_decrease_sum ntriv

theorem FW_maximal_alphabet (P : Finset ℕ) (u : List ℕ) (i j : ℕ)
  (all_pers : ∀ p ∈ P, u.HasPeriod p) (m_ne_zero : pmin P ≠ 0) (i_in_u : i < u.length)
  (j_in_u : j < u.length) (eq : (GFW P u.length)[i]? = (GFW P u.length)[j]?) : u[i] = u[j] := by
    let m:= pmin P; let w:= GFW P (u.length); let k:= u.length;
    let Q := reduced P; let u' := drop m u; let w' := GFW Q (u.length - m)

    -- have m_ne_zero: pmin P ≠ 0 := by exact pmin_pos.mpr non_triv
    -- have m_mem_pos: m ∈ P \ {0} := by exact pmin_mem.mpr non_triv
    have m_mem: m ∈ P := by exact pos_pmin_mem m_ne_zero
    have Q_m_ne_zero: pmin Q ≠ 0 := by exact reduced_nontriv_iff.mp m_ne_zero
    have w'_len: w'.length = k - m := by
      unfold w'; rw[GFW_length]; exact Q_m_ne_zero
    have u'_len: u'.length = k - m := by exact length_drop

    have w_len : w.length = k := GFW_length P u.length m_ne_zero
    have w'_eq_u'len: w'.length = u'.length := by simp_all only [length_drop, w', u']
    --nasel aesop; ale pridal tam spoustu zbytecnosti

    have u_per_m : u.HasPeriod m := by exact all_pers m m_mem

    -- Taming the option

    have j_in_w: j < w.length := by omega
    have i_in_w: i < w.length := by omega
    rw[getElem?_eq_getElem j_in_w, getElem?_eq_getElem i_in_w] at eq
    rw[Option.some_inj] at eq

    /- The proof is by induction on the construction of GFW.
      The base case is trivial: all letters are distinct. -/
    by_cases case: u.length ≤ m -- with base_case main_case
    · have gfw: GFW P u.length = List.range k := by
        rw[GFW, if_neg m_ne_zero, if_pos]; simp[m,case]
      have : w[i]? = some i := by
        unfold w; rw[gfw]; simp[k]; exact getElem?_range i_in_u
      have wi : w[i] = i := by exact (getElem_eq_iff i_in_w).mpr this
      have : w[j]? = some j := by
        unfold w; rw[gfw]; simp[k]; exact getElem?_range j_in_u
      have wj : w[j] = j := by exact (getElem_eq_iff j_in_w).mpr this
      have ij: i = j := by
        rwa[wi,wj] at eq
      exact getElem_congr rfl ij i_in_u

    /- Two basic ideas for the main case:
    1. The inductive construction of GFW is to extend `w'` by its prefix of length `m`.
    Since `u` is supposed to have a period `m`, the same construction applies to `u`.
    2. Since both `u` and `w` have a period `m`, we work with `i%m`,
    that is, we consider the prefix of length `m` only.

    The main idea is slightly complicated if `u'` (and `w'`) is shorter than `m.`
    Then we have to consider separately the new positions of `w`, defined not by `w'`
    but by `range m` (see definitions of `prepend` and `takelen`).

    Accordingly we disinguish "ordinary" and "special" cases.
    -/
    · cases le_or_gt (w'.length) (i % m)  with-- special ordinary
      -- `w[i%m]` is a "new" letter
      | inl special =>
        have new_letter : w[i] = i ∧ i%m = i := by
          apply GFW_new_letters u.length i (by omega)
          exact special

      -- then also `w[i%m]` is a "new" letter
        have j_special: w'.length ≤ j % m := by
          by_contra j_mod_small; simp at j_mod_small
          have j_in_gfw: j%m < w.length := by omega --jak pomocí simpu??
            -- simpa[w_len,w'_len] using j_mod_small
          have j_old: w[j] < k-m := by
            exact GFW_old_letters u.length j (by omega) j_in_w j_mod_small
          have i_old: w[i] < k-m := by
              rwa[eq]
          have sed_contra : k-m ≤ w[i] := (new_letter.1.symm ▸ (new_letter.2 ▸ (w'_len ▸ special)))
          exact not_le_of_gt i_old sed_contra -- or just omega, even without sed_contra

        have new_letter_j : w[j] = j ∧ j%m = j := by
          apply GFW_new_letters u.length j (by omega)
          exact j_special

        have : i = j := by omega
        /- simple rw[this] fails, because it should be applied even to the proof that `i`
        is in the domain; `getElem_congr` is crucial -/
        exact getElem_congr rfl this i_in_u -- the case `special` concluded

        -- now `i` is not special, therefore also `j` is not special
      | inr ordinary =>
        have j_mod_in_w' : j%m < w'.length := by
          by_contra j_special; simp at j_special
          have new_letter_j : w[j] = j ∧ j%m = j := by
           apply GFW_new_letters u.length j (by omega); exact j_special
          have i_old: w[i] < k-m := by
            exact GFW_old_letters u.length i (by omega) i_in_w ordinary
          have j_old: j < k-m := by omega
          omega

        -- Indeces

        have i_mod_in_u : i%m < u.length := by omega
        have j_mod_in_u : j%m < u.length := by omega
        have i_mod_in_u' : i%m < u'.length := by omega
        have j_mod_in_u' : j%m < u'.length := by omega
        have i_mod_in_w  : i%m < w.length := by omega
        have j_mod_in_w  : j%m < w.length := by omega
        have i_mod_in_w' : i%m < w'.length := by omega
        have j_mod_in_w' : j%m < w'.length := by omega

        -- Period of u

        have u_mod_m (a : ℕ) (a_in: a < u.length) (a_mod_in: a%m < u.length) : u[a] = u[a % m] := by
          have option:  u[a]? = u[a % m]? := (hasPeriod_iff_mod.mp u_per_m) a a_in
          rw[getElem?_eq_getElem a_in, getElem?_eq_getElem a_mod_in] at option
          rwa[Option.some_inj] at option

        -- Period of u'

        have u'_all_pers : (∀ p ∈ Q, u'.HasPeriod p) := by
            intro p mem; refine periods_reduce_periods u (by omega) all_pers p mem

        have m_mem_Q: m ∈ Q := pos_min_reduced_mem m_ne_zero

        have u'_per_m : u'.HasPeriod m := by exact u'_all_pers m m_mem_Q

        -- Period of w'

        have w_per_m: w.HasPeriod m := by
          unfold w; exact GFW_all_periods P k m (by omega)

        have w_mod_m (a : ℕ) (a_in: a < w.length) (a_mod_in: a%m < w.length) : w[a] = w[a % m] := by
          have option:  w[a]? = w[a % m]? := (hasPeriod_iff_mod.mp w_per_m) a a_in
          rw[getElem?_eq_getElem a_in, getElem?_eq_getElem a_mod_in] at option
          rwa[Option.some_inj] at option


        have u'_pref: u' <+: u := by exact period_pref_drop (all_pers m m_mem)

        have w'_pref: w' <+: w := by exact GFW_prefix m_ne_zero (by omega)

        have IH  (h : w'[i%m]? = w'[j%m]?) : u'[i%m] = u'[j%m] := by
          have eq1: w'[i%m]? = (GFW Q u'.length)[i % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (i % m)
          have eq2: w'[j%m]? = (GFW Q u'.length)[j % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (j % m)
          rw[eq1,eq2] at h
          have u_len_decreases: u'.length < u.length := by omega
          exact (FW_maximal_alphabet Q u' (i%m) (j%m) u'_all_pers
            Q_m_ne_zero i_mod_in_u' j_mod_in_u') h

        exact calc
          u[i] = u[i%m]  := by exact u_mod_m i i_in_u i_mod_in_u  -- by period of u
          _    = u'[i%m] := by exact Eq.symm (IsPrefix.getElem u'_pref  i_mod_in_u') --prefix
          _    = u'[j%m] := by
              apply IH;
              rw[getElem?_eq_getElem i_mod_in_w', getElem?_eq_getElem j_mod_in_w', Option.some_inj]
              exact calc
                w'[i % m] = w[i % m] := by exact IsPrefix.getElem w'_pref  i_mod_in_w' -- by prefix
                _         = w[i] := by exact (w_mod_m i i_in_w i_mod_in_w).symm -- by period of w
                _         = w[j] := by exact eq -- assumption
                _         = w[j % m] := by exact w_mod_m j j_in_w j_mod_in_w -- by period of w
                _         = w'[j % m] := by exact Eq.symm (IsPrefix.getElem w'_pref j_mod_in_w')
                          -- by prefix
          _    = u[j%m]  := by exact IsPrefix.getElem u'_pref j_mod_in_u' -- by prefix
          _    = u[j]    := by exact (u_mod_m j j_in_u j_mod_in_u).symm -- by period of u
  termination_by u.length
    decreasing_by
  exact u_len_decreases
