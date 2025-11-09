-- Clean version
import CANT2025.PeriodicityLemma
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Init.Data.Nat.Div.Basic

open List Finset Nat

variable {P : Finset ℕ}

--###############################
-- # Data structure

/- We have two conflicting desires. First, we want a structure for which
positive minimum, and gcd are easy to define, and for which basic properties
are already implemented. From this point of view, Finset is a good choice.

Second, we want to be easily able to evaluate simple examples. For this purpose, a list would
be better.
-/

variable {a b : Prop}
variable {p : a ↔ b}
#check @propext a b p
#check propext p

example : 1 > 0 := by omega

example : True := by
  let ⟨n, hn⟩ : ∃ n : ℕ, n > 0 := ⟨1, by omega⟩
  trivial

example (h : ∃ n : ℕ, n > 0) : True := by
  let ⟨n, hn⟩ := h
  trivial

variable {m n : ℕ}
variable {h : 0 < n}


theorem test {m n : ℕ} (h : 0 < n) (dvd : m ∣ n) :
m ≤ n := le_of_dvd h dvd

#check le_of_dvd h
#check test h

#check Exists.intro

#check Exists

example : ∃ n : ℕ, n > 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_pos_of_ne_zero (by decide)
  exact ⟨n, hn⟩

/-
--variable {a : ℕ → Prop}

universe u

variable {α : Type 1}

-- m is a natural number index in Type or Nat depending on context
variable (m : Nat)

-- product of m copies of Nat as a function space
def ProdNat_as_Pi : Type := Fin m → Nat

#check ProdNat_as_Pi m      -- : Type
#check (Fin 3 → Nat)       -- : Type   -- example for m = 3


#check (∀ x : Type 1, x = x)    -- : Prop
#check (fun a : ℕ => @rfl ℕ a)       -- : ∀ x, x = x
#check (fun _ : ℕ => ℕ)


#check x : ℕ, a x
#check ∀ x : ℕ, x = x
#check fun x : ℕ => a x
#check List.append
#check fun a b h => @le_of_dvd a b h
#check 2 ∣ 4
#check Finset.gcd
#check Nat.gcd
#check gcd
#check Dvd
#check fun (a b : ℕ) => a ∣ b
#check Dvd ℕ
#check (Dvd Nat)
#check instDvd
#check (@Dvd.dvd ℕ instDvd)
#check Dvd.dvd 2 4
#check 2 ∣ 4 →  0 < 1


example {a b : Prop} (h1 : a → b) (h2 : b → a) : a ↔ b := Iff.intro h1 h2

--example (h1 : a → b) (h2 : b → a) : a ↔ b := Iff.intro h1 h2
-/

def pmin (P : Finset ℕ) := (P \ {0}).min.getD 0

lemma pmin_pos : pmin P ≠ 0 ↔ (P \ {0}).Nonempty := by
  apply Iff.intro
  · intro pos
    by_contra not
    simp_all [pmin, Option.getD, not_nonempty_iff_eq_empty.mp not]
  · intro nontriv
    have min_ex : ∃ m, (P \ {0}).min = some m := min_of_nonempty nontriv
    let ⟨m,some_m⟩ := min_ex
    have mem: pmin P ∈ P \ {0} := by
     rw[pmin,some_m]
     simp only [Option.getD_some]
     exact mem_of_min some_m
    simp_all

lemma pmin_zero : pmin P = 0 ↔ ¬ (P \ {0}).Nonempty := (not_iff_comm.mp pmin_pos).symm

lemma mem_singdiff : k ∈ P \ {a} ↔ k ∈ P ∧ k ≠ a := by simp_all

lemma pmin_mem : pmin P ∈ P \ {0} ↔ (P \ {0}).Nonempty := by
 apply Iff.intro
 · intro mem; by_contra emp
   exact (mem_singdiff.mp mem).2 (pmin_zero.mpr emp)
   -- pěkná netriviální kombinace
 · intro nonemp
   have pos : pmin P ≠ 0 := pmin_pos.mpr nonemp
   have g: pmin P ∈ P \{0} := by
    have min_ex : ∃ m, (P \ {0}).min = some m := min_of_nonempty nonemp
    let ⟨m, some_m⟩ := min_ex
    rw [pmin,some_m]
    simp only [Option.getD_some]
    exact Finset.mem_of_min some_m
   simp_all
-- pomocné: jinam

lemma mem_pmin_pos (mem : k ∈ P \ {0}) : pmin P ≠ 0 := by
  intro zero
  have not_nemp := pmin_zero.mp zero
  have emp : P \ {0} = ∅ := by exact not_nonempty_iff_eq_empty.mp not_nemp
  simp_all

lemma empty_minus_iff : ¬ (P \ {a}).Nonempty ↔ ∀ x ∈ P, x = a := by
   rw[Finset.Nonempty]; simp

lemma nonempty_minus_iff : (P\{a}).Nonempty ↔ ∃ x ∈ P, x ≠ a := by
  rw[Finset.Nonempty]; simp only [mem_sdiff, Finset.mem_singleton]

lemma pmin_min (mem : p ∈ (P \ {0})) : pmin P ≤ p := by
   have nonemp : (P \ {0}).Nonempty := by
     rw[Finset.Nonempty]; use p
   -- exact nonempty_iff_ne_empty.mpr (ne_empty_of_mem mem)
   have min_ex : ∃ m, (P \ {0}).min = some m := min_of_nonempty nonemp
   let ⟨m, some_m⟩ := min_ex
   rw [pmin,some_m]
   simp only [Option.getD_some]
   have le: (P \ {0}).min ≤ p := min_le mem
   exact (WithTop.le_coe some_m).mp le

--###############################
-- # Gcd

lemma gcd_pos_gcd : P.gcd id = (P \ {0}).gcd id := by
  rw[Finset.gcd_eq_gcd_filter_ne_zero];
  have eq: {x ∈ P | x ≠ 0} = P \ {0} :=  by
  -- nutno připomenout extenzionalitu
    simp[Finset.ext_iff]
  simp_all

lemma pos_gcd_pos : P.gcd id ≠ 0 ↔ (P \ {0}).Nonempty := by
     apply Iff.intro
     · intro neg
       simp [Iff.not Finset.gcd_eq_zero_iff] at neg
       exact nonempty_minus_iff.mpr neg
     · intro nemp zero; rcases nemp with ⟨x,x_mem⟩; simp at x_mem
       exact x_mem.2 ((gcd_eq_zero_iff.mp zero) x x_mem.1)

--###############################
-- # Period

instance {α : Type u} [DecidableEq α] (w : List α) (p : ℕ) : Decidable (w.HasPeriod p) := by
   rewrite[HasPeriod]
   exact inferInstance

lemma prefix_iff_indeces (v w : List α) : (v <+: w) ↔ (∀ i < v.length, v[i]? = w[i]?) := by
   apply Iff.intro;
   · intro pref j len
     simp_all[IsPrefix.getElem pref]
   · intro all
     match v with
     | []  => simp
     | h :: t =>
        have wnemp : w ≠ [] := by
           intro emp; have contr := emp ▸ all 0; simp at contr
        let (hw :: tw) := w
        have hs0 : (h :: t)[0]? = (hw :: tw)[0]? := by
         have all0 := all 0 (zero_lt_succ t.length)
         simp_all
        have hs : h = hw := by simp at hs0; exact hs0
        have allt: ∀ i < t.length, t[i]? = tw[i]? := by
           intro j j_less
           have all1 := all (j+1)
           simp_all [getElem?_cons_succ]
        have IH := (prefix_iff_indeces t tw).mpr allt
        simp_all

lemma period_pref_drop (per : w.HasPeriod p) : drop p w <+: w := by
  rw [HasPeriod] at per
  have : take p w ++ drop p w <+: take p w ++ w := by
     rw[take_append_drop]; exact per
  exact (prefix_append_right_inj (take p w)).mp this

lemma HasPeriod_mod {α : Type u} [DecidableEq α] (p i : ℕ) (w : List α)
  (per : w.HasPeriod p) (less : i < w.length) : w[i]? = w[i%p]? := by
  by_cases p_zero: p = 0
  · rw [p_zero, mod_zero]
  · cases lt_or_ge i p with
    | inl small =>
      have eq : i%p = i := by exact mod_eq_of_lt small
      rw[eq]
    | inr large =>
      have len' : i - p < w.length := by omega
      have IH: w[i-p]? = w[(i-p) % p]? := HasPeriod_mod p (i-p) w per len'
      rw[hasPeriod_iff_getElem?] at per
      have minus: i - p < w.length - p := by omega
      have per' := per (i-p) minus
      simp [large, IH] at per'
      have mod : i % p = (i - p)%p := by exact mod_eq_sub_mod large
      simpa [mod] using per'.symm

lemma HasPeriod_iff_mod {α : Type u} [DecidableEq α] (p : ℕ) (w : List α) : (w.HasPeriod p) ↔
    (∀ i < w.length, w[i]? = w[i%p]?) := by
   apply Iff.intro
   · intro per
     · intro i less; exact HasPeriod_mod p i w per less
   · intro mod
     rw[hasPeriod_iff_getElem?]; intro i less
     have less1 : i + p < w.length := by omega
     have less2 : i < w.length := by omega
     have mod1 : w[i+p]? = w[(i+p) % p]? := mod (i+p) less1
     have mod2 : w[i]? = w[i % p]? := mod i less2
     have eq: (i+p) % p = i % p := by exact add_mod_right i p
     rw[mod1,eq, mod2]

-- ##################################
-- # Reduced

def redper (P : Finset ℕ) := (fun x ↦ if x = pmin P then pmin P else x - pmin P)

def reduced (P : Finset ℕ) := Finset.image (redper P) P

example (a b : Prop) : (a ↔ b) ↔ (¬ a ↔ ¬ b) := by exact Iff.symm not_iff_not

lemma redper_id (i : ℕ) (mem : i ∈ P) : (redper P) i = i ↔ i = 0 ∨ i = pmin P := by
   by_cases i = (pmin P)
   · simp_all[redper]
   · by_cases zero : (pmin P) = 0
     · have emp: ¬(P \ {0}).Nonempty := pmin_zero.mp zero
       have i_zero : i = 0 := by
            simp_all; cases emp with all_goals simp_all
       simp[i_zero, redper, zero]
     · rw[redper]; simp_all; omega

lemma per_reduced_mem (per : p ∈ P) (large : pmin P < p) : p - pmin P ∈ (reduced P)\{0} := by
 simp [reduced, redper]
 apply And.intro
 · apply Exists.intro p;
   simp_all; intro contr; simp_all;
 · omega

theorem redper_sum_less (non_triv : ∃ p ∈ P \ {0}, p ≠ pmin P) : P.sum (redper P) < P.sum id := by
 -- by definition, reduced periods decrease
 have le: ∀ i ∈ P, (redper P) i ≤ id i := by
   intro i mem; rw[redper]; cases eq_or_ne i (pmin P); all_goals simp_all
 let ⟨p, p_mem', p_not_m⟩ := non_triv
 have p_mem : p ∈ P := by
     simp_all
  -- it remains to show that at least one decreases strictly, thanks to a ready made lemma
 apply Finset.sum_lt_sum le
 · by_contra not_ex; simp at not_ex
   -- assume there is no grater, then all are equal
   have p_id : (redper P) p = p := le_antisymm (le p p_mem) (not_ex p p_mem); clear le not_ex
   -- but that means that they are either m or zero
   have but := (redper_id p p_mem).mp p_id;
   -- contradicting the assumption
   simp_all

lemma reduced_triv_iff : pmin P = 0 ↔ pmin (reduced P) = 0 := by
  simp only [pmin_zero, empty_minus_iff]
  apply Iff.intro
  · intro all x mem
    simp[reduced, redper] at mem
    let ⟨a,⟨mem_a,eq_a⟩⟩ := mem
    simp[all a mem_a] at eq_a
    simp[eq_a.symm];
    -- zajímavá komplikace; to be se v Isabelle nestalo
    intro; simp_all
  · intro all x mem
    simp[reduced, redper] at all
    by_cases triv : (pmin P ∈ P)
     --simp_all potrebuje if_pos rfl
    · simp_all[(if_pos rfl) ▸ (all (pmin P) triv)]
    · have emp: ¬ (P \ {0}).Nonempty := by
       intro c; have aux:= pmin_mem.mpr c; simp_all
      exact (empty_minus_iff).mp emp x mem

lemma reduced_nontriv_iff : pmin P ≠ 0 ↔ pmin (reduced P) ≠ 0 := by
  exact not_iff_not.mpr reduced_triv_iff

lemma pos_min_reduced_mem (not_triv : pmin P ≠ 0) : pmin P ∈ (reduced P)\{0} := by
  have nemp : (P \ {0}).Nonempty := by exact pmin_pos.mp not_triv
  have mem: pmin P ∈ P := by have mem:= pmin_mem.mpr nemp; simp_all
  simp [redper, reduced]
  apply And.intro _ not_triv
  use pmin P; simp_all

lemma reduced_mem_or (k : ℕ) (pos : k ≠ 0) : k ∈ (reduced P) \ {0} ↔
  k = pmin P ∨ k + pmin P ∈ (P \ {0}) := by
    apply Iff.intro
    · intro k_mem
      apply Decidable.or_iff_not_imp_left.mpr; intro neq
      simp_all [reduced]
      let ⟨a,⟨a_mem,a_eq⟩⟩ := k_mem
      -- apply Exists.elim k_mem; intro a a_mem
      have a1 : a ≠ pmin P := by
        intro f;
        rewrite [redper, if_pos f] at a_eq
        exact neq a_eq.symm
      have k_plus : a = k + pmin P := by
        rewrite [redper, if_neg a1] at a_eq; rw [a_eq.symm]; omega
      exact k_plus.symm ▸ a_mem
    · intro or; apply Or.elim or
      · intro k_eq
        have mem := pos_min_reduced_mem (k_eq ▸ pos); simp_all
      · intro k_plus
        simp_all [reduced, redper]
        use (k + pmin P); simp_all
-- ########################################
-- # Fine Wilf

lemma nonepty_of_pmin_ne_gcd (pmin_ne_gcd : pmin P ≠ P.gcd id) : (P \ {0}).Nonempty := by
    by_contra emp'
    have emp: (P \ {0}) = ∅ := by exact not_nonempty_iff_eq_empty.mp emp'
    have gcd_zer: (P \ {0}).gcd id = 0 := by
      rw[emp]; exact Finset.gcd_empty
    rw[gcd_pos_gcd, gcd_zer] at pmin_ne_gcd
    apply pmin_ne_gcd
    by_contra pos; exact emp' (pmin_pos.mp pos)

lemma reduce_decrease_sum (pmin_ne_gcd : pmin P ≠ P.gcd id) : (reduced P).sum id < P.sum id := by
  -- empty set would have gcd equal to posmin
  have nontriv: (P \ {0}).Nonempty := by exact nonepty_of_pmin_ne_gcd pmin_ne_gcd
  rw[gcd_pos_gcd] at pmin_ne_gcd
  have le: (reduced P).sum id ≤ P.sum (redper P) := by
      apply sum_image_le_of_nonneg; simp
  apply lt_of_le_of_lt le; clear le
  refine redper_sum_less ?_
  -- also singletom would have gcd equal to posmin
  have sing: (P \ {0}) ≠ {pmin P} := by
      intro min; simp_all
  -- singleton is dealt with by predicate nontrivial
  have nontrivial: (P \ {0}).Nontrivial :=
    (Finset.nontrivial_iff_ne_singleton (pmin_mem.mpr nontriv)).mpr sing
  let ⟨p,⟨mem, neq⟩⟩ := Nontrivial.exists_ne nontrivial (pmin P)
  use p

def FWL (P : Finset ℕ) : ℕ :=
    if eq: pmin P = gcd P id then
        pmin P-1
    else
      (pmin P + max (pmin P-1) (FWL (reduced P)))
termination_by P.sum id
decreasing_by
 exact reduce_decrease_sum eq

def takelen (n : ℕ) (w : List ℕ) := take n (w ++ (drop w.length (range n)))

@[simp]
lemma takelen_len (n : ℕ) (w : List ℕ) : (takelen n w).length = n := by
   simp_all [takelen]; exact le_add_tsub

@[simp]
lemma takelen_short (n : ℕ) (w : List ℕ) (short : w.length ≤ n) :
  takelen n w = w ++ (drop w.length (range n)) := by simp_all[takelen]

lemma interval_sing (n : ℕ) (pos : n ≠ 0) : drop (n-1) (range n) = [n-1] := by
  simp[(succ_pred_eq_of_ne_zero pos) ▸ @List.range_succ (n-1)]

def prepend (n : ℕ) (w : List ℕ) := takelen n w ++ w

lemma prepend_len (n : ℕ) (w : List ℕ) : (prepend n w).length = w.length + n := by
   simp_all [takelen,prepend]; omega

def GFW (P : Finset ℕ) (k : ℕ) : List ℕ :=
 if pmin P = 0 then []
 else
   if k ≤ pmin P then range k
    else prepend (pmin P) (GFW (reduced P) (k-pmin P))

lemma GFW_length (P : Finset ℕ) (k : ℕ) (not_triv : pmin P ≠ 0) : length (GFW P k) = k := by
  by_cases short : k ≤ pmin P
  · rw [GFW, if_neg not_triv, if_pos short]; simp
  · have not_triv' := fun x ↦ not_triv ((reduced_triv_iff).mpr x)
    have len := GFW_length (reduced P) (k - pmin P) not_triv'
    rw [GFW, if_neg not_triv, if_neg short, prepend_len]; omega

def FWword (P : Finset ℕ) : List ℕ := GFW P (FWL P)

lemma pref_prolong {u v w z : List α} (pref : u <+: w ++ z) (pref' : z <+: v) : u <+: w ++ v := by
  let ⟨t, ht⟩ := pref'; rewrite[← ht, ← append_assoc]
  let ⟨t, ht⟩ := pref; rewrite[← ht]; simp

lemma take_split (u v : List α) (n : ℕ) (len : length u ≤ n) :
 take n (u ++ v) = u ++ take (n - length u) v := by
  simp [(Nat.add_sub_cancel' len) ▸ @take_add α (u ++ v) (length u) (n - length u)]

lemma take_pref_of_le_length (v w : List α) (pref : v <+: w) (len : p ≤ v.length) :
  take p w = take p v := by
   let ⟨t,eq⟩ := pref;  nth_rw 1 [eq.symm]; simp [take_append_of_le_length, len]

lemma period_suffix_period (v w : List α) (suf : v <:+ w) (per : w.HasPeriod p) :
  v.HasPeriod p := by
   let ⟨u, eq⟩ := suf; simp_all [hasPeriod_factor_hasPeriod u v [] p]

lemma pref_prod_le (w : List α) (pref1 : u <+: v ++ w) (len : u.length ≤ v.length) :
  u <+: v := by exact (isPrefix_append_of_length len).mp pref1

lemma periodicity_lemma_step (u v w : List α) :
 (u++w <+: u ++ (u++w) ∧ u++w <+: (u++v) ++ (u++w)) ↔ w <+: u ++ w ∧ w <+: v ++ w := by
   simp[prefix_append_right_inj u]; intro pref_u
   apply Iff.intro
   · intro pref_uv
     let ⟨s,eq⟩ := pref_u; rw[← eq, ← append_assoc] at pref_uv
     exact pref_prod_le _ pref_uv (by simp)
   · intro pref_v; exact  pref_prolong pref_v pref_u

lemma periods_drop (u w : List α) (k : ℕ) (per1 : (u ++ w).HasPeriod u.length)
  (per2 : (u ++ w).HasPeriod (u.length + k)) : w.HasPeriod k := by
    simp_all[HasPeriod]
    rw[take_append] at per2
    have p: w <+: take k w ++ (u ++ w) := by
      have s0 : take (u.length + k) u = u := take_of_length_le (le_add_right u.length k)
      have s1: u ++ w <+: u ++ take k w ++ (u ++ w) := by
        simp_all
      simp_all [prefix_append_right_inj u]
    let ⟨s,eq⟩ := per1
    rw[eq.symm] at p
    rw[(append_assoc (take k w) w s).symm] at p
    have len : w.length ≤ (take k w ++ w).length := by simp
    exact (isPrefix_append_of_length len).mp p

lemma periods_reduce_periods (w : List ℕ) (long : pmin P < w.length)
  (pers : ∀ p ∈ (P \ {0}), w.HasPeriod p) :
  (∀ q ∈ (reduced P)\{0}, (drop (pmin P) w).HasPeriod q) := by
 intro q q_mem'
 have q_mem := mem_singdiff.mp q_mem'
 have nemp: ((reduced P)\{0}).Nonempty := by
    have nemp: ((reduced P)\{0}) ≠ ∅ := by exact ne_empty_of_mem q_mem'
    exact nonempty_iff_ne_empty.mpr nemp
 have pos_Q: pmin (reduced P) ≠ 0 := by exact pmin_pos.mpr nemp
 have pos: pmin P ≠ 0 := by
   intro zero;
   have notnemp:= pmin_zero.mp (reduced_triv_iff.mp zero)
   exact notnemp nemp
 let m := pmin P; let Q := reduced P
 have P_nemp : (P \ {0}).Nonempty := by exact pmin_pos.mp pos
 have m_mem: pmin P ∈ (P \ {0}) := by exact pmin_mem.mpr P_nemp
 have per1 : w.HasPeriod m := by exact pers m m_mem
 cases (reduced_mem_or q q_mem.2).mp q_mem' with -- min plus
 | inl min =>
   rewrite[min]
   exact period_suffix_period (drop (pmin P) w) w (drop_suffix (pmin P) w) per1
 | inr plus =>
   have per2: w.HasPeriod (q + (pmin P)) := by
     refine pers (q + pmin P) plus
   simp_all
   refine periods_drop (take m w) (drop m w) q ?per1 ?per2
   · simp_all [take_append_drop m w, m, min_eq_left_of_lt long]
   · have sum: pmin P + q = q + pmin P := add_comm (pmin P) q
     simp_all [take_append_drop m w, m, min_eq_left_of_lt long]

@[simp]
lemma nemp_pos_len (w : List α) (nemp : w ≠ []) : w.length ≠ 0 := by
  intro zero; apply nemp; exact length_eq_zero_iff.mp zero

lemma all_long_periods (w : List α) (len : w.length ≤ m) (nemp : w ≠ []) : w.HasPeriod m := by
   have mpos: m ≠ 0 := by
     intro zero; apply nemp; simp_all [length_eq_zero_iff]
   rw[HasPeriod, take_of_length_le len]
   simp_all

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

lemma periods_prepend (w : List ℕ) (m k : ℕ) (per1 : w.HasPeriod m) (per2 : w.HasPeriod k) :
  (prepend m w).HasPeriod  (m + k) := by
   have per1': (prepend m w).HasPeriod  m := period_prepend w m per1; clear per1
   rw[HasPeriod,←takelen_take_add,prepend]; rw[HasPeriod] at per1'
   rw[HasPeriod] at per2;
   have per3 : w <+: takelen m w ++ w := by
    simp_all[prepend]
   have : takelen m w ++ w <+: takelen m w ++ take k w ++ (takelen m w ++ w) :=
     (((periodicity_lemma_step  (takelen m w) (take k w) w).mpr) (And.intro per3 per2)).2
   simp_all[append_assoc, prefix_append_right_inj]

lemma periods_prepend_periods (w : List ℕ) (red_pers : ∀ q ∈ (reduced P) \ {0}, w.HasPeriod q) :
  (∀ p ∈ P \ {0}, (prepend (pmin P) w).HasPeriod p) := by
  intro p mem'
  have pmem := (mem_singdiff).mp mem'
  have pos : pmin P ≠ 0 := by exact mem_pmin_pos mem'
  · -- let Q := reduced P; let m := pmin P
    have Q_mem : pmin P ∈ (reduced P)\{0} := pos_min_reduced_mem pos
    by_cases min_per : p = (pmin P)
    · simp_all[period_prepend w (pmin P) (red_pers (pmin P) Q_mem)]
    · have p_ge: pmin P ≤ p := by exact pmin_min mem'
      have p_split: (pmin P) + (p - (pmin P)) = p := by omega
      refine (p_split ▸ (periods_prepend w (pmin P) (p - (pmin P)))) ?per1 ?per2
      · exact red_pers (pmin P) Q_mem
      · have pm_pos: p - (pmin P) ≠ 0 := by omega
        have p_gt: (pmin P) < p := by omega
        have diff_mem: p - (pmin P) ∈ (reduced P)\{0} :=  per_reduced_mem pmem.1 p_gt
        exact red_pers (p - (pmin P)) diff_mem

lemma GFW_all_periods (P : Finset ℕ) (k p : ℕ) (per : p ∈ P \ {0}) :
  (GFW P k).HasPeriod  p := by
    let m := pmin P; let Q := reduced P;
    have pmem := mem_singdiff.mp per
    have m_pos: m ≠ 0 := by exact mem_pmin_pos per
    cases (le_or_gt k m) with
    | inl short =>
       have k_le_p: k ≤ p := le_trans short (pmin_min per)
       rw[HasPeriod, GFW]
       simp_all[m]
    | inr not_short =>
      have reduced_pers (q : ℕ) (qmem : q ∈ (reduced P)\{0}) : (GFW Q (k-m)).HasPeriod q := by
        refine GFW_all_periods Q (k - m) q ?_
        simp_all[Q]
      have not_le: ¬ k ≤ m := by omega
      have gfw : GFW P k = prepend m (GFW Q (k-m)) := by
           rw [GFW]
           simp[m, not_le, m_pos, Q]
      exact (gfw ▸ (periods_prepend_periods (GFW Q (k - m)) reduced_pers)) p per

lemma GFW_prefix (ne_zero : pmin P ≠ 0) (lt_k : pmin P < k) :
  GFW (reduced P) (k - pmin P) <+: GFW P k := by
    have gfw : GFW P k = prepend (pmin P) (GFW (reduced P) (k - pmin P)) := by
      rw[GFW, if_neg ne_zero, if_neg]; simp_all
    have drop: drop (pmin P) (GFW P k) = GFW (reduced P) (k - pmin P) := by
      rw[prepend] at gfw; rw[gfw]; apply List.drop_left'
      exact takelen_len (pmin P) (GFW (reduced P) (k - pmin P))
    have per : (GFW P k).HasPeriod  (pmin P) := by
      apply GFW_all_periods
      apply pmin_mem.mpr; exact pmin_pos.mp ne_zero
    have := period_pref_drop per
    rwa[drop] at this

lemma reduced_gcd_eq (P : Finset ℕ) : (reduced P).gcd id = P.gcd (redper P) := by
    rw[reduced]
    exact Eq.symm gcd_eq_gcd_image

lemma reduced_gcd : (reduced P).gcd id = P.gcd id := by
  by_cases nontriv : (P \ {0}).Nonempty
  · refine dvd_antisymm ?div1 ?div2;
    · rw[reduced_gcd_eq]
      rw[gcd_pos_gcd]
      refine Finset.dvd_gcd ?g1
      /- by showing that P.gcd (redper P) divides every b from P
      and this is becasue P.gcd (redper P) divides both (pmin P) and b - (pmin P)
      since these are two elements of reduced P -/
      intro b b_mem
      have dvd1 : P.gcd (redper P) ∣ (pmin P) := by
            have m_mem: pmin P ∈ (P \ {0}) := pmin_mem.mpr nontriv
            have pmin_id: pmin P = (redper P) (pmin P) := by rw[redper]; simp
            rw[pmin_id]
            exact Finset.gcd_dvd (mem_singdiff.mp (pmin_mem.mpr nontriv)).1
      have le: pmin P ≤ b := pmin_min b_mem
      by_cases min: b = pmin P
      · simp_all
      · have red_b: (redper P) b = b - pmin P := by
          rw[redper]
          simp[min]
        have dvd2 : P.gcd (redper P) ∣ b - pmin P := by
            rw[←red_b]
            exact Finset.gcd_dvd (mem_singdiff.mp b_mem).1
        exact (dvd_sub_iff_left le dvd1).mp dvd2
      /- similarly, we show  P.gcd id ∣ P.gcd (redper P)
      by showing that P.gcd id divides every b from reduced P -/
    · rw[@gcd_pos_gcd (reduced P)]
      refine Finset.dvd_gcd ?g2
      intro b b_mem
      have dvd1 : P.gcd id ∣ pmin P := by
        have m_mem: pmin P ∈ P := (mem_singdiff.mp (pmin_mem.mpr nontriv)).1
        exact Finset.gcd_dvd m_mem
      cases (reduced_mem_or b (mem_singdiff.mp b_mem).2).mp b_mem with -- min plus
      | inl min =>
        simp_all
      | inr plus =>
        have dvd2 : P.gcd id ∣ b + pmin P :=  Finset.gcd_dvd (mem_singdiff.mp plus).1
        exact (Nat.dvd_add_iff_left dvd1).mpr dvd2
  · aesop

lemma prepend_periods {α : Type u} [DecidableEq α] (p n : ℕ) (w : List α) (dvd : p ∣ n)
  (len : n ≤ w.length) (per : w.HasPeriod p) : (take n w ++ w).HasPeriod p := by
    by_cases zero: n = 0
    -- zapomenutý případ n = 0
    · simp_all
    · rw[HasPeriod_iff_mod];
      have mod_w : ∀ i < w.length, w[i]? = w[i % p]? := by
        exact fun i a => HasPeriod_mod p i w per a
      have per' := per; simp[HasPeriod_iff_mod] at per';
      -- have p_pos: 0 < p := zero_lt_of_ne_zero
      simp[len]
      intro i less_i
      have mod_p: ∀ j < n + length w, (take n w ++ w)[j]? = w[j%p]? := by
         intro j less_j
         by_cases pref: j < n
         -- indeces within take n w can be reduced due to the period of w
         · exact calc
            (take n w ++ w)[j]? = (take n w)[j]? := by
              refine getElem?_append_left ?_; simp_all
            _ = w[j]? := by exact getElem?_take_of_lt pref
            _ = w[j%p]? := by refine mod_w j ?_; omega
         -- larger indeces are indeces of w decreased by n
         · have j_minus: j - n < w.length := by omega
           have j_mod: (j - n)%p = j%p := by
            convert_to (j - p*(n/p))%p = j%p -- pouzita fancy metoda convert_to
            · rw[Nat.mul_div_cancel' dvd]
            refine sub_mul_mod ?_
            rw[Nat.mul_div_cancel' dvd]
            simp_all
           exact calc
            (take n w ++ w)[j]? = w[j-n]? := by
              convert_to (take n w ++ w)[j]? = w[j-(take n w).length]?
              · simp_all
              refine getElem?_append_right ?_; simp_all
             _ = w[(j-n)%p]? := by refine mod_w (j-n) ?_; omega
             _ = w[j%p]? := by rw[j_mod]
      have p_le_n : p ≤ n := le_of_dvd (by omega) dvd
      have p_pos : p ≠ 0 := by exact ne_zero_of_dvd_ne_zero (by omega) dvd
      have less_mod: i%p < n + w.length := by
       have : i % p < p := mod_lt i (by omega); omega
      rw [mod_p i less_i, mod_p (i%p) less_mod, mod_mod]

theorem multiperiodicity_lemma (P : Finset ℕ) (w : List ℕ) (len : FWL P < w.length)
  (pers : ∀ p ∈ P \ {0}, w.HasPeriod p) (nemp : (P \ {0}).Nonempty) : w.HasPeriod (P.gcd id) := by
    let Q := reduced P; let m := pmin P; set d := P.gcd id; let w' := drop m w
    have gcd_pos: d ≠ 0 := by exact pos_gcd_pos.mpr nemp
    by_cases gcd_triv: d ∈ P
    · simp_all [d]
    · have m_mem: m ∈ (P \ {0}) := by exact pmin_mem.mpr nemp
      have not_gcd: m ≠ d := by intro; simp_all
      have m_pos: m ≠ 0 := by exact pmin_pos.mpr nemp
      have m_le: m ≤ FWL P := by
        rw [FWL]; simp_all[m,d]
      have m_less : m < w.length := by omega
      have fwl: FWL P = m + max (m-1) (FWL Q) := by
          simp_all [m,d,Q]; rw [FWL]; simp [not_gcd]
      have gcd_Q: Q.gcd id = d := by exact reduced_gcd
      have Q_nemp: (Q\{0}).Nonempty := by
        rw[pos_gcd_pos.symm, gcd_Q]; simpa
      have IH: w'.HasPeriod d := by
        rw[←gcd_Q]
        refine multiperiodicity_lemma Q w' ?len' ?all_pers' Q_nemp
        · exact List.lt_length_drop (by omega)
        · intro q q_mem
          simp [w']; exact periods_reduce_periods w m_less pers q q_mem

      have m_ne_d : m ≠ d := by simp_all
      have w'_len: m ≤ w'.length := by
        rw[FWL] at len
        simp [m_ne_d, m, d] at len
        unfold w'; rw[length_drop]
        omega
      have w_eq: take m w' ++ w' = w := by
        unfold w'
        have per_m: w.HasPeriod m := by exact pers m m_mem
        rw[HasPeriod] at per_m
        have drop_per : drop m w <+: w := by
          simpa [take_append_drop, per_m] using @prefix_append_right_inj ℕ (drop m w) w (take m w)
        have take_after_drop : take m (drop m w) = take m w := by
          let ⟨s,eq⟩ := drop_per;
          have goal: take m (drop m w ++ s) = take m (drop m w) := by
            exact take_append_of_le_length w'_len
          rw [eq] at goal; exact goal.symm
        rw[take_after_drop]
        exact take_append_drop m w
      refine (w_eq ▸ prepend_periods d m w' ?_ ?_ IH)
      · exact gcd_dvd (mem_singdiff.mp m_mem).1
      · exact w'_len
    termination_by P.sum id
    decreasing_by
      exact reduce_decrease_sum not_gcd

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
       simp_all only [length_nil, not_lt_zero]
    have m_ne_zero: pmin P ≠ 0 := by exact Nat.ne_zero_of_lt m_pos
    have i_lt_k : i < k := by
      simpa [GFW_length P k m_ne_zero] using i_in_gfw
    have w'_len: w'.length = k - m := GFW_length (reduced P) (k - pmin P)
      (reduced_nontriv_iff.mp m_ne_zero)
    have i_less_m : i < m := by
      by_contra le; simp at le
      have mod_eq_mod : i%m = (i-m)%m := by exact mod_eq_sub_mod le
      have minus_lt : i - m < k - m := Nat.sub_lt_sub_right le i_lt_k
      have mod_lt: i%m < k -m := by
        simpa[mod_eq_mod] using (mod_lt_of_lt minus_lt)
      have sed_contra : k - m ≤ i%m := by simpa[w'_len] using i_new
      exact (Nat.lt_le_asymm mod_lt) sed_contra

    have i_mod_m : i%m = i := by exact mod_eq_of_lt i_less_m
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
       simp_all only [length_nil, not_lt_zero]
    have m_ne_zero: pmin P ≠ 0 := by exact Nat.ne_zero_of_lt m_pos

    have m_mem: m ∈ P \ {0} :=  pmin_mem.mpr (pmin_pos.mp m_ne_zero)
    have per_m : w.HasPeriod m := GFW_all_periods P k m m_mem
    have mod_m : ∀ i < w.length, w[i]? = w[i % m]? := (HasPeriod_iff_mod m w).mp per_m

    have w_form: w = prepend m w' := by
      unfold w; rw[GFW, if_neg, if_neg]; all_goals omega

    exact
      calc
        w[i] = w[i]? := by exact (getElem?_eq_getElem i_in_gfw).symm
        _ = w[i%m]? := by exact HasPeriod_mod m i w per_m i_in_gfw
        _ = (takelen m w' ++ w')[i%m]? := by rw [w_form, prepend]
        _ = (takelen m w')[i%m]? := by
                refine List.getElem?_append_left ?_
                rw[takelen_len];  exact mod_lt i m_pos
        _ = (take m w')[i%m]? := by
              rw[takelen, take_append]
              refine List.getElem?_append_left ?_
              have i_mod_lt : i%m < m := mod_lt i m_pos
              simp[i_old, i_mod_lt]
        _ = w'[i%m]? := by
              refine getElem?_take_of_lt ?_
              exact mod_lt i m_pos
        _ = w'[i%m] := by exact getElem?_eq_getElem i_old
        _ < k - m :=  by
              refine GFW_alphabet (reduced P) (k-m) w'[i%m] ?_
              unfold w'; exact getElem_mem i_old

theorem FW_length_correct (P : Finset ℕ) (ntriv : pmin P ≠ P.gcd id) :
  ¬ (GFW P (FWL P)).HasPeriod (P.gcd id) := by
   let m:= pmin P; let d:= P.gcd id; let Q:= reduced P; let w:= GFW P (FWL P)
   have nemp: (P \ {0}).Nonempty := by exact nonepty_of_pmin_ne_gcd ntriv
   have m_pos: m ≠ 0 := by exact pmin_pos.mpr nemp
   have m_mem: m ∈ P := by
     have : pmin P ∈ P \ {0} := pmin_mem.mpr nemp; simp_all[m]
   -- m is not 1, otherwise it would be gcd
   have m_gt_1: 1 < m := by
      by_contra not_less
      have m_1: m = 1 := by omega
      have dvd : P.gcd id ∣ m := by exact gcd_dvd m_mem
      rw[m_1] at dvd
      have gcd_1: P.gcd id = 1 := by exact eq_one_of_dvd_one dvd
      unfold m at m_1; rw[m_1,gcd_1] at ntriv; exact ntriv rfl
   have Q_m_pos: pmin Q ≠ 0 := by exact reduced_nontriv_iff.mp m_pos
     -- reduced_triv_iff: takto přímočará věta je pro exact daleko
   have d_pos: d ≠ 0 := by exact pos_gcd_pos.mpr nemp
   --have Q_pmin_le: pmin Q ≤ m := by ...
   have d_le_m: d ≤ m := by
     refine (le_of_dvd ?_ (gcd_dvd m_mem)); omega


   have len_step: FWL P = m + max (m-1) (FWL Q) := by
      rw[FWL]; aesop

   have len1: FWL Q < FWL P := by omega
   have len2: ¬ FWL P ≤ m := by omega

   have fw_step: w = prepend m (GFW Q (FWL P - m)) := by
     unfold w
     rw(config := {occs := .pos [1]})[GFW]
     rw[if_neg];
     · rw[if_neg]; exact len2;
     · exact m_pos
   by_cases optimal: m - 1 ≤ FWL Q
   · intro d_per
     have fwlen: FWL Q = FWL P - m := by omega
     have nemp_step: GFW Q (FWL Q) ≠ [] := by
       intro nil; rw[eq_nil_iff_length_eq_zero] at nil
       rw[GFW_length Q (FWL Q) Q_m_pos] at nil
       omega
     rw[fwlen.symm] at fw_step
     have per_red: (GFW Q (FWL Q)).HasPeriod (Q.gcd id) := by
       --- důležitý krok pro indukci
       unfold Q; rw[reduced_gcd]
       rw[prepend] at fw_step
       refine hasPeriod_factor_hasPeriod (takelen m (GFW Q (FWL Q)))
          (GFW Q (FWL Q)) [] d ?_
       rw[←fw_step, append_nil]; exact d_per
     have Q_triv: pmin Q = Q.gcd id := by
       by_contra Q_ntriv
       exact (FW_length_correct Q Q_ntriv) per_red
     have fw_Q_len: FWL Q = d - 1 := by
        rw[FWL]; simp[Q_triv, d]; rw[reduced_gcd]
     omega
   · have fw_len : FWL P - m = m - 1 := by omega
     have len : (GFW Q (m-1)).length = m-1 := by exact GFW_length Q (m - 1) Q_m_pos
     have len_le : (GFW Q (m - 1)).length ≤ m := by
        simp[GFW_length Q (m - 1) Q_m_pos]
     have fw : w = GFW Q (m-1)++[m-1]++GFW Q (m-1) := by
        rw[prepend, fw_len] at fw_step
        rw[takelen_short m (GFW Q (m-1)) len_le, len, interval_sing m m_pos] at fw_step
        exact fw_step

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
  (all_pers : ∀ p ∈ P \ {0}, u.HasPeriod p) (non_triv : (P \ {0}).Nonempty) (i_in_u : i < u.length)
  (j_in_u : j < u.length) (eq : (GFW P u.length)[i]? = (GFW P u.length)[j]?) : u[i] = u[j] := by
    let m:= pmin P; let w:= GFW P (u.length); let k:= u.length;
    let Q := reduced P; let u' := drop m u; let w' := GFW Q (u.length - m)

    have m_ne_zero: pmin P ≠ 0 := by exact pmin_pos.mpr non_triv
    have m_mem_pos: m ∈ P \ {0} := by exact pmin_mem.mpr non_triv
    have Q_m_ne_zero: pmin Q ≠ 0 := by exact reduced_nontriv_iff.mp m_ne_zero
    have w'_len: w'.length = k - m := by
      unfold w'; rw[GFW_length]; exact Q_m_ne_zero
    have u'_len: u'.length = k - m := by exact length_drop

    have w_len : w.length = k := GFW_length P u.length m_ne_zero
    have w'_eq_u'len: w'.length = u'.length := by simp_all only [length_drop, w', u']
    --nasel aesop; ale pridal tam spoustu zbytecnosti

    have u_per_m : u.HasPeriod m := all_pers m m_mem_pos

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
    #check le_or_gt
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
          have option:  u[a]? = u[a % m]? := ((HasPeriod_iff_mod m u).mp u_per_m) a a_in
          rw[getElem?_eq_getElem a_in, getElem?_eq_getElem a_mod_in] at option
          rwa[Option.some_inj] at option

        -- Period of u'

        have u'_all_pers : (∀ p ∈ Q\{0}, u'.HasPeriod p) := by
            intro p mem; exact periods_reduce_periods u (by omega) all_pers p mem

        have m_mem_Q: m ∈ Q\{0} := pos_min_reduced_mem m_ne_zero

        have u'_per_m : u'.HasPeriod m := by exact u'_all_pers m m_mem_Q

        -- Period of w'

        have w_per_m: w.HasPeriod m := by
          unfold w; exact GFW_all_periods P k m (by omega)

        have w_mod_m (a : ℕ) (a_in: a < w.length) (a_mod_in: a%m < w.length) : w[a] = w[a % m] := by
          have option:  w[a]? = w[a % m]? := ((HasPeriod_iff_mod m w).mp w_per_m) a a_in
          rw[getElem?_eq_getElem a_in, getElem?_eq_getElem a_mod_in] at option
          rwa[Option.some_inj] at option


        have u'_pref: u' <+: u := by exact period_pref_drop (all_pers m m_mem_pos)

        have w'_pref: w' <+: w := by exact GFW_prefix m_ne_zero (by omega)

        have Q_nemp: (Q\{0}).Nonempty := by exact pmin_pos.mp Q_m_ne_zero

        have IH  (h : w'[i%m]? = w'[j%m]?) : u'[i%m] = u'[j%m] := by
          have eq1: w'[i%m]? = (GFW Q u'.length)[i % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (i % m)
          have eq2: w'[j%m]? = (GFW Q u'.length)[j % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (j % m)
          rw[eq1,eq2] at h
          have u_len_decreases: u'.length < u.length := by omega
          exact (FW_maximal_alphabet Q u' (i%m) (j%m) u'_all_pers Q_nemp i_mod_in_u' j_mod_in_u') h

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
