import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Upto
import CANT2025.PeriodicityLemma

open List Finset

variable {P : Finset ℕ}
variable {α : Type*}

open Nat

namespace List

variable {p q r : Prop}

#check 0 = 1
#check fun (h : (p → q)) r => h r
#check fun p q => p ∨ q
#check fun (p : Prop) (q : Prop) => p → q
#check Or

example (p q : Prop) (H : p) (h : p → q) : q := by exact h H

/- axiom contr : (0 : ℕ) = 1
#check contr
example (r : Prop)  : r := by
  have : (0 : ℕ) ≠ 1 := by omega
  exact False.elim (this contr)
-/

#check true

example (b : Bool) : Prop := by exact b = true
example (b : Bool) : Prop := b = false
example (b : Bool) : Prop := by exact b = false
example (n : ℕ) : Prop := n = 0
example (b : Bool) (hb : b = true) (h : 1 + 1 = 2) : b ↔ (1 + 1 = 2) := by
  exact (iff_true_right h).mpr hb
-- example (b : Bool) (hb : b = true)  (h : 1 + 1 = 2) : b ↔ h :=
-- type mismatch

example (p : Prop) (h1 : p) (h2 : p) : h1 = h2 := by exact rfl -- proof irrelevance
example (p q : Prop) (iff : p ↔ q) : p = q := by exact propext iff


--###############################
-- # Data structure

/--
Minimal positive number in a Finset of natural numbers.
Returns zero if there is no positive element.
-/
def Finset.pmin (P : Finset ℕ) := (P \ {0}).min.getD 0

/-- The positive minimum of a finite set is zero
if either the set is empty, or it is `{0}`. -/
lemma pmin_zero_iff : P.pmin = 0 ↔ ∀ x ∈ P, x = 0 := by
  cases eq_or_ne (P \ {0}).min ⊤ with
  | inl top =>
     rw[Finset.pmin, top, WithTop.top]; simp; aesop
  | inr some_m =>
     have : P.pmin = (P \ {0}).min := Option.getD_of_ne_none some_m 0
     constructor
     · intro zero
       have : 0 ∈ (P \ {0}) := Finset.mem_of_min (by aesop)
       simp_all
     · intro all
       have emp : (P \ {0}) = ∅ := by
         rwa [sdiff_eq_empty_iff_subset, subset_singleton_iff']
       aesop

@[simp]
lemma pmin_singleton (p : ℕ) : ({p} : Finset ℕ).pmin = p := by
  by_cases p_pos : p = 0
  · have : ∀ x ∈ ({p} : Finset ℕ), x = 0 := by aesop
    rw [p_pos]; rw [p_pos] at this; exact (pmin_zero_iff.mpr this)
  · have : ({p} : Finset ℕ) \ {0} = {p} := by aesop
    rw [Finset.pmin, this]; aesop

lemma pmin_min (p : ℕ) (mem : p ∈ P) (p_pos : p ≠ 0) : P.pmin ≤ p := by
   have mem': p ∈ P \ {0} := by
     simp_all
   have nonemp : (P \ {0}).Nonempty := by
    rw[Finset.Nonempty]; use p
   have min_ex : ∃ m, (P \ {0}).min = some m := min_of_nonempty nonemp
   let ⟨m, some_m⟩ := min_ex
   rw [Finset.pmin,some_m]
   simp only [Option.getD_some]
   have le: (P \ {0}).min ≤ p := min_le mem'
   exact (WithTop.le_coe some_m).mp le

lemma gcd_pos_gcd : P.gcd id = (P \ {0}).gcd id := by
  rw[Finset.gcd_eq_gcd_filter_ne_zero];
  have eq: {x ∈ P | x ≠ 0} = P \ {0} :=  by
    simp[Finset.ext_iff]
  simp_all

lemma pos_gcd_pos : P.gcd id = 0 ↔ P.pmin = 0 := by
  rw [Finset.gcd_eq_zero_iff, pmin_zero_iff]; exact Lex.forall

-- ##################################
-- # Reduced

def Finset.redper (P : Finset ℕ) := (fun x ↦ if x = P.pmin then P.pmin else x - P.pmin)

def Finset.reduced (P : Finset ℕ) := P.image P.redper

lemma reduced_empty_iff : P.reduced = ∅ ↔ P = ∅ := by
   rw[Finset.reduced]; exact image_eq_empty

lemma reduced_ne_empty_iff : P.reduced ≠ ∅ ↔ P ≠ ∅ := by
   rw[Finset.reduced, ne_eq, image_eq_empty]

lemma redper_id (i : ℕ) (mem : i ∈ P) : P.redper i = i ↔ i = 0 ∨ i = P.pmin := by
   cases eq_or_ne i (P.pmin) with
   | inl min => simp_all[Finset.redper]
   | inr not_min =>
       cases eq_or_ne (P.pmin) 0 with
       | inl zero => simp_all [(pmin_zero_iff.mp zero) i mem]
       | inr pos => rw[Finset.redper]; simp_all; omega

theorem redper_sum_less (non_triv : ∃ p ∈ P, p ≠ 0 ∧ p ≠ P.pmin) : P.sum P.redper < P.sum id := by
 -- by definition, reduced periods decrease
  have le: ∀ i ∈ P, P.redper i ≤ id i := by
    intro i mem; rw[Finset.redper]; cases eq_or_ne i (P.pmin); all_goals simp_all
  let ⟨p, p_mem', p_not_m⟩ := non_triv
  have p_mem : p ∈ P := by
      simp_all
    -- it remains to show that at least one decreases strictly, thanks to a ready made lemma
  apply Finset.sum_lt_sum le
  · by_contra not_ex; simp at not_ex
    -- assume there is no grater, then all are equal
    have p_id : P.redper p = p := Nat.le_antisymm (le p p_mem) (not_ex p p_mem); clear le not_ex
    -- but that means that they are either m or zero
    have but := (redper_id p p_mem).mp p_id;
    -- contradicting the assumption
    simp_all

lemma pmin_mem : P.pmin ∈ P ↔ P ≠ ∅ := by
  constructor
  · exact (ne_empty_of_mem ·)
  · intro nonemp; rw[Finset.pmin];
    by_cases emp: (P \ {0}).Nonempty
    · let ⟨p, p_some⟩ := min_of_nonempty emp
      have p_mem : p ∈ P \ {0} := mem_of_min p_some
      aesop
    · aesop

lemma pos_pmin_mem (pmin_pos : P.pmin ≠ 0) : P.pmin ∈ P := by
    rw[pmin_mem]; intro emp; exact pmin_pos (emp ▸ rfl)

lemma reduced_triv_iff : P.pmin = 0 ↔ P.reduced.pmin = 0 := by
  simp only [pmin_zero_iff]
  constructor
  · intro all x mem
    simp only [Finset.reduced, mem_image, Finset.redper] at mem
    let ⟨a,⟨mem_a,eq_a⟩⟩ := mem
    simp only [all a mem_a] at eq_a; aesop
  · intro all x mem
    simp only [Finset.reduced, mem_image, Finset.redper] at all
    have pmin_mem: P.pmin ∈ P := pmin_mem.mpr (ne_empty_of_mem mem)
    have : ∀ a ∈ P, (if a = P.pmin then P.pmin else a - P.pmin) = 0 := by
      simpa [Finset.reduced, Finset.redper] using all
    simp_all[(if_pos rfl) ▸ (this (P.pmin) pmin_mem)]

lemma reduced_nontriv_iff : P.pmin ≠ 0 ↔ P.reduced.pmin ≠ 0 := by
  exact not_iff_not.mpr reduced_triv_iff

lemma pos_min_reduced_mem (not_triv : P.pmin ≠ 0) : P.pmin ∈ P.reduced := by
  have nemp : P ≠ ∅ := by
     intro emp; exact not_triv (emp ▸ rfl)
  have mem : P.pmin ∈ P := by
   have mem := pmin_mem.mpr nemp; simp_all
  simp only [Finset.reduced, mem_image, Finset.redper, ite_eq_left_iff]
  use P.pmin; simp_all

lemma reduced_mem_or (k : ℕ) (pos : k ≠ 0) :
    k ∈ P.reduced ↔ k = P.pmin ∨ k + P.pmin ∈ P := by
  constructor
  · intro k_mem;
    · by_cases k_pmin : k = P.pmin
      · exact Or.inl k_pmin
      simp_all [Finset.reduced]
      let ⟨a,⟨a_mem,a_eq⟩⟩ := k_mem
      have a1 : a ≠ P.pmin := by
        intro f;
        rewrite [Finset.redper, if_pos f] at a_eq
        exact k_pmin a_eq.symm
      have k_plus : a = k + P.pmin := by
        rewrite [Finset.redper, if_neg a1] at a_eq; rw [a_eq.symm]; omega
      exact k_plus.symm ▸ a_mem
  · intro or; apply Or.elim or
    · intro k_eq
      have mem := pos_min_reduced_mem (k_eq ▸ pos); simp_all
    · intro k_plus
      simp_all [Finset.reduced, Finset.redper]
      use (k + P.pmin); simp_all

-- ########################################
-- # Multiperiodici y

example (a b : ℕ) : a ≠ b ↔ ¬ a = b := by simp

lemma pmin_pos_of_pmin_ne_gcd (pmin_ne_gcd : P.pmin ≠ P.gcd id) : P.pmin ≠ 0 := by
    intro zero
    have : P.gcd id = 0 := by
      rw[Finset.gcd_eq_zero_iff]; simp only [id_eq]; exact pmin_zero_iff.mp zero
    simp_all

lemma pmin_mem_of_pmin_ne_gcd (pmin_ne_gcd : P.pmin ≠ P.gcd id) : P.pmin ∈ P := by
  have : P ≠ ∅ := by
      intro emp
      have : P.pmin = 0 := by rw[Finset.pmin, emp]; aesop
      aesop
  exact pmin_mem.mpr this

lemma ex_of_pmin_ne_gcd (pmin_ne_gcd : P.pmin ≠ P.gcd id) : ∃ p ∈ P, p ≠ 0 ∧ p ≠ P.pmin := by
    by_contra all;
    have all': ∀ p ∈ P, p = 0 ∨ p = P.pmin := by
      intro p p_mem
      rcases Nat.eq_zero_or_pos p with rfl | pos_q;
      · simp
      · aesop
    have := pmin_mem_of_pmin_ne_gcd pmin_ne_gcd
    have dvd1 : P.gcd id ∣ P.pmin := by
      exact Finset.gcd_dvd this
    have dvd2 : P.pmin ∣ P.gcd id := by
      apply Finset.dvd_gcd
      intro b b_mem
      rcases all' b b_mem with rfl | pos_q;
      · simp
      · rw[pos_q]; exact dvd_refl (P.pmin)
    exact pmin_ne_gcd (Nat.dvd_antisymm dvd2 dvd1)

lemma reduce_decrease_sum (pmin_ne_gcd : P.pmin ≠ P.gcd id) : P.reduced.sum id < P.sum id := by
  -- empty set would have gcd equal to posmin
  have le: P.reduced.sum id ≤ P.sum P.redper := by
      apply sum_image_le_of_nonneg; simp
  apply lt_of_le_of_lt le; clear le
  apply redper_sum_less
  exact ex_of_pmin_ne_gcd pmin_ne_gcd

def FWlength (P : Finset ℕ) : ℕ :=
    if eq: P.pmin = gcd P id then
        P.pmin-1
    else
      (P.pmin + max (P.pmin-1) (FWlength P.reduced))
termination_by P.sum id
decreasing_by
 exact reduce_decrease_sum eq

#eval Nat.gcd 0 (3 : ℕ)

lemma diff_eq_gcd_of_diff_dvd (p q : ℕ) (diff_dvd_q : p - q ∣ q) : (p - q) = p.gcd q := by
  by_cases diff_pos : p - q = 0
  · simp_all
  have : p - q + q = p := by omega
  have := (this ▸ (Nat.dvd_add_right (dvd_refl (p - q))).mpr diff_dvd_q)
  exact Nat.dvd_antisymm (Nat.dvd_gcd this diff_dvd_q)
   (Nat.dvd_sub (p.gcd_dvd_left q) (p.gcd_dvd_right q))

lemma finset_gcd_nat_gcd (p q : ℕ) : Finset.gcd {p, q} id = p.gcd q := by
      have eq : insert q {p} = ({p, q} : Finset ℕ) := by aesop
      have : Finset.gcd (insert q {p}) id =
        Nat.gcd (id q) (Finset.gcd {p} id) := Finset.gcd_insert
      rw[eq] at this
      simp_all[Nat.gcd_comm q p]

lemma reduced_gcd_eq (P : Finset ℕ) : P.reduced.gcd id = P.gcd P.redper := by
    rw[Finset.reduced]
    exact Eq.symm gcd_eq_gcd_image

lemma reduced_gcd :  P.reduced.gcd id = P.gcd id := by
  -- lépe vyřešit prázdný případ?; zdá se, že neprázdnost je potřeba jen pro dvd1 v první větvi
  refine dvd_antisymm ?div1 ?div2;
  · suffices ∀ b ∈ P, P.gcd P.redper ∣ b by
      have h := Finset.dvd_gcd this; rwa[← reduced_gcd_eq] at h
      -- by showing that P.gcd P.redper divides every b from P
      -- and this is becasue P.gcd P.redper divides both (P.pmin)
      -- and b - (P.pmin) since these are two elements of reduced P
    intro b b_mem
    rcases eq_or_ne b 0 with rfl | b_pos;
    · exact Nat.dvd_zero (P.gcd P.redper)
    have dvd : P.gcd P.redper ∣ P.pmin := by
      rcases eq_or_ne (P.pmin) 0 with zero | pos;
      · rw [zero]; exact Nat.dvd_zero (P.gcd P.redper)
      · exact (reduced_gcd_eq P ▸ (Finset.gcd_dvd (pos_min_reduced_mem pos)))
    rcases eq_or_ne b P.pmin with rfl | b_large
    · exact dvd
    have le: P.pmin ≤ b := by exact (pmin_min b b_mem b_pos)
    have red_b: P.redper b = b - P.pmin := by
        rw[Finset.redper, if_neg b_large]
    exact (Nat.dvd_sub_iff_left le dvd).mp (red_b ▸ (Finset.gcd_dvd b_mem))
    -- similarly, we show  P.gcd id ∣ P.gcd P.redper
    -- by showing that P.gcd id divides every b from reduced P
  · suffices ∀ b ∈ P.reduced, P.gcd id ∣ b from Finset.dvd_gcd this
    intro b b_mem
    rcases eq_or_ne b 0 with rfl | b_pos
    · simp_all
    have dvd : P.gcd id ∣ P.pmin := by
      cases eq_or_ne (P.pmin) 0 with
      | inl =>  simp_all
      | inr pos => exact Finset.gcd_dvd (pos_pmin_mem pos)

    cases (reduced_mem_or b b_pos).mp b_mem with
    | inl eq => simp_all
    | inr plus =>
      have dvd2 : P.gcd id ∣ b + P.pmin := Finset.gcd_dvd plus
      exact (Nat.dvd_add_iff_left dvd).mpr dvd2

lemma periods_drop (u w : List α) (k : ℕ)
    (per1 : HasPeriod (u ++ w) u.length) (per2 : HasPeriod (u ++ w) (u.length + k)) :
    HasPeriod w k := by
  rw [HasPeriod]; rw [HasPeriod] at per1;  rw[HasPeriod, take_append] at per2
  have p: w <+: take k w ++ (u ++ w) := by
    have s0 : take (u.length + k) u = u := take_of_length_le (Nat.le_add_right u.length k)
    have s1: u ++ w <+: u ++ take k w ++ (u ++ w) := by
      simp_all
    simp_all [prefix_append_right_inj u]
  let ⟨s,eq⟩ := per1
  have : u ++ w = w ++ s:= by simp_all
  rw[this] at p
  rw[(append_assoc (take k w) w s).symm] at p
  have len : w.length ≤ (take k w ++ w).length := by simp
  exact (isPrefix_append_of_length len).mp p

lemma periods_reduce_periods (w : List ℕ) (long : P.pmin < w.length)
    (pers : ∀ p ∈ P, HasPeriod w p) :
    (∀ q ∈ P.reduced, HasPeriod (drop (P.pmin) w) q) := by
 intro q q_mem'
 rcases Nat.eq_zero_or_pos q with rfl | pos_q
 · simp_all
 let m := P.pmin; let Q := P.reduced
 have m_mem_P : P.pmin ∈ P := by
   rw [pmin_mem]; intro emp; rw [reduced_empty_iff.symm] at emp; simp_all only [notMem_empty]
 have take_m_len: (take m w).length = m := length_take_of_le (Nat.le_of_lt long)
 cases (reduced_mem_or q (Nat.ne_of_gt pos_q)).mp q_mem' with
 | inl min =>
    rewrite[min]
    apply hasPeriod_factor_hasPeriod (take (P.pmin) w) (drop (P.pmin) w) [] P.pmin
    aesop
 | inr plus =>
   refine periods_drop (take m w) (drop m w) q ?per1 ?per2
   · rw [take_append_drop m w, take_m_len]
     exact pers m m_mem_P
   · rw [take_append_drop m w,take_m_len, m.add_comm q]
     exact pers (q + m) plus

lemma length_of_long_nontriv (w : List ℕ) (len : FWlength P < w.length)
    (nontriv : P.pmin ≠ P.gcd id) : P.pmin ≤ w.length - P.pmin := by
  rw[FWlength, dite_eq_ite, if_neg nontriv] at len
  omega

lemma append_of_long_period_nontriv (w : List ℕ) (len : FWlength P < w.length)
    (per : HasPeriod w (P.pmin)) (nontriv : P.pmin ≠ P.gcd id) :
    take P.pmin (drop P.pmin w) ++ drop P.pmin w = w := by
  have w'_len: P.pmin ≤ (drop P.pmin w).length := by
    have := length_of_long_nontriv w len nontriv; rwa[length_drop]
  have : take P.pmin (drop P.pmin w) ++ drop P.pmin w = take P.pmin w ++ drop P.pmin w := by
    let ⟨s,eq⟩ := per.drop_prefix P.pmin
    exact (append_left_inj (drop P.pmin w)).mpr (eq ▸ take_append_of_le_length w'_len).symm
  rwa [take_append_drop] at this

theorem finsetGcd (P : Finset ℕ) (w : List ℕ) (len : FWlength P < w.length)
    (pers : ∀ p ∈ P, HasPeriod w p) : HasPeriod w (P.gcd id) := by
  let d := P.gcd id; let Q := P.reduced; let m := P.pmin; let w' := drop m w
  by_cases d_pos : d = 0
  · simp[d,d_pos]
  by_cases d_mem : d ∈ P
  · exact pers d d_mem
  have m_mem : m ∈ P := by
     apply pmin_mem.mpr; intro emp; aesop
  have m_ne_d : m ≠ d := by aesop
  have m_le_minus : m ≤ w.length - m := length_of_long_nontriv w len m_ne_d
  have IH: HasPeriod  w' d := by
    have m_less : m < w.length := by omega
    have w'_len: FWlength Q < w'.length := by
      have : FWlength P = m + max (m - 1) (FWlength Q) := by
        unfold m; rw [FWlength, dite_eq_ite, if_neg m_ne_d]
      exact lt_length_drop (by omega)
    have : Q.gcd id = d := reduced_gcd
    exact (this ▸ (finsetGcd Q w' w'_len (periods_reduce_periods w m_less pers)))
  have ext_per : HasPeriod (take m w' ++ w') d := by
    have w'_len : m ≤ w'.length := by rw[length_drop]; omega
    exact extend_periods_left d m w' (Finset.gcd_dvd m_mem) w'_len IH
  have ext_eq: take m w' ++ w' = w := by
    exact append_of_long_period_nontriv w len (pers (Finset.pmin P) m_mem) m_ne_d
  exact (ext_eq ▸ ext_per)
termination_by P.sum id
decreasing_by
  exact reduce_decrease_sum m_ne_d

lemma allProofsAreTheSame (P : Finset ℕ) (w : List ℕ) (p1 : HasPeriod w (P.gcd id))
 (p2 : HasPeriod w (P.gcd id)) : p1 = p2 := rfl

#check fun a b => a = b

/-- The length for two periods is the one appearing in the Periodicity Lemma `HasPeriod.gcd`. -/
lemma FWlength_two_pers (p q : ℕ) (not_dvd1 : ¬ p ∣ q) (not_dvd2 : ¬ q ∣ p) :
    FWlength {p, q} = p + q - p.gcd q - 1 := by
  have q_pos : q ≠ 0 := by intro zero; exact not_dvd1 (zero ▸ (Nat.dvd_zero p))
  have p_pos : p ≠ 0 := by intro zero; exact not_dvd2 (zero ▸ (Nat.dvd_zero q))
  cases hyp : compare p q with
  | lt => -- if `p` is less than `q`, switch the two periods
      have p_lt_q := Nat.compare_eq_lt.mp hyp
      have switch : {p, q} = ({q, p} : Finset ℕ) := by aesop
      exact (add_comm p q ▸ p.gcd_comm q ▸ switch ▸ FWlength_two_pers q p not_dvd2 not_dvd1)
  | eq =>
      have p_eq_q := Nat.compare_eq_eq.mp hyp
      have : {p, q} = ({p} : Finset ℕ) := by simp_all
      have : Finset.pmin {p, q} = Finset.gcd {p, q} id := by
        rw[this]; simp_all
      rw[FWlength]; aesop
  | gt =>
      have q_lt_p := Nat.compare_eq_gt.mp hyp; clear hyp
      have min_q : Finset.pmin {p, q} = q := by
        have : {p, q} \ {0} = ({p, q} : Finset ℕ) := by simp_all; omega
        rw[Finset.pmin, this]; simp_all
        exact min_eq_right_of_lt q_lt_p
      have gcd_nat := finset_gcd_nat_gcd p q
      have red_eq : Finset.reduced {p, q} = {p - q, q} := by
        rw[Finset.reduced]; simp_all[Finset.redper]; aesop
      have nontriv : ¬ q = p.gcd q := by
        intro eq; exact not_dvd2 (eq.symm ▸ (Nat.gcd_dvd_left p q))
      rw[FWlength, min_q, gcd_nat, red_eq, dite_eq_ite, if_neg nontriv]
      have p_neq_q : p ≠ q := by omega
      have gcd_stable:  (p - q).gcd q = p.gcd q := by
        rw[Nat.gcd_sub_self_left (le_of_lt q_lt_p)]
      have not_dvd' : ¬ q ∣ (p - q) := by
        intro dvd
        have sum : p - q + q = p := by omega
        have dvd1 : q ∣ p := by
          have := (@Nat.dvd_add_right q (p-q) q dvd).mpr (dvd_refl q); rwa[sum] at this
        exact not_dvd2 dvd1
      by_cases dvd' : (p - q) ∣ q
      · have eq_gcd : (p - q) = p.gcd q := diff_eq_gcd_of_diff_dvd p q dvd'
        have diff_le : p - q ≤ q := by rw[eq_gcd]; exact Nat.gcd_le_right p (by omega)
        have diff_pos : p - q ≠ 0 := by omega
        have diff_min : Finset.pmin {p - q, q} = p - q := by
          have : {p - q, q} \ {0} = ({p - q, q} : Finset ℕ) := by simp_all; omega
          rw[Finset.pmin, this]; simp_all
          exact gcd_nat
        have red_gcd' : Finset.gcd {p - q, q} id = (p - q).gcd q := finset_gcd_nat_gcd (p - q) q
        have : FWlength {p - q, q} = (p - q) - 1 := by
          rw[FWlength, dite_eq_ite, diff_min, red_gcd']; simp_all
        have max_eq : max (q - 1) (p - q - 1) = q - 1 := by
          have : p.gcd q ≤ q := Nat.gcd_le_right p (by omega)
          have : (p.gcd q - 1) ≤ (q - 1) := by exact Nat.sub_le_sub_right this 1
          rw[eq_gcd]; omega
        rw[← eq_gcd, this, max_eq]; omega
      · have gcd_le_diff := Nat.le_of_dvd (Nat.sub_pos_of_lt q_lt_p)
            (Nat.dvd_sub (p.gcd_dvd_left q) (p.gcd_dvd_right q))
        have : FWlength ({p - q, q} : Finset ℕ) = p - q + q - (p - q).gcd q - 1 :=
          FWlength_two_pers (p - q) q dvd' not_dvd'
        rw[this, gcd_stable]; omega

end List
