-- Funnční pracovní verze
import CANT2025.PeriodicityLemma
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Upto
-- import Mathlib.Tactic.Firstorder
-- import Lean.Tactic.Conv

open List Finset

variable {P : Finset ℕ}


--###############################
-- # Hints

#check Prop
#check Sort 0
#check Sort 1
#check Type
#check Type 0

#check IsSuffix
#check IsPrefix

#eval Nat.gcd 1 0

example (p q : Prop) : (p → q) → (¬ q → ¬ p) := fun a b c => b (a c)

-- a is a proposition; it is true iff it has a proof,
-- i.e. there exists an object of type a
example (a : Prop) (h : a) : Nonempty a := by exact Nonempty.intro h

#check True

example {a : Prop} (h : a) : a ↔ True := iff_true_intro h

#check Nat.dvd_refl
example (a : ℕ) : (a ∣ a) := by exact Nat.dvd_refl a

instance Bool.idableEqTrue (b : Bool) : Decidable (b = true) := by
   exact b.decEq true

example (a b : ℕ) (h : a < b) : a ⊓ b = a := by exact min_eq_left_of_lt h

example (a b : ℕ) (e1 : a = b) (e2 : b = c) : a = c := Eq.trans e1 e2

example (a b c : ℕ) (less : a < b - c) : a < b := Nat.lt_of_lt_of_le less (Nat.sub_le b c)

example (a b c : ℕ) : Nat.min (Nat.min a b) c = Nat.min a (Nat.min b c) :=  Nat.min_assoc a b c

example (a : ℕ) : 0 ≠ a + 1 := Nat.zero_ne_add_one a

#check Nat.add_one_ne_zero

lemma nemp_hd_tl {x : α} (t : List α) (emp_tail : t.tail = [])
  (nemp : t ≠ []) : t = [t.headD x] := by
  match t with
  | ht :: tt => exact congrArg (cons ht) emp_tail

example (a b c : ℕ) (le : a ≤ b) (less : b < c) : a < c := by
  exact Nat.lt_of_le_of_lt le less

example (x : α) (h : α) (t : List α) : x ∈ t → x ∈ h :: t := Mem.tail h

example (h : α) (t : List α) (all : ∀ x ∈ (h :: t), x = h) : ∀ x ∈ t, x = h := by
  intro x mem
  exact all x (Mem.tail h mem)

example (x : α) (p : x ∈ []) : False := by
  exact (mem_nil_iff x).mp p

#check not_mem_nil
#check mem_nil_iff

#check range

#eval List.range 5

#check range'
#eval range' 2 3

#check range'_inj.mp rfl
#check not_or.mp

--example (pa : a) : a ∨ a :=
#check (or_self_iff).mpr
#check fun a => (@or_self_iff a).mpr

lemma double_or (pa : a) : a ∨ a := Or.inr pa
#check double_or
#check fun {a} (pa : a) => (Or.inr pa)
#check fun pa  => Or.inr pa

example (p : α → Prop) (mem : a ∈ []) : p a := (not_mem_nil mem).elim

-- by simp_all only [not_mem_nil, IsEmpty.forall_iff, implies_true]
  -- fun a (e : a ∈ []) => @False.elim (p a) (not_mem_nil a e)

#check length_mergeSort
#check Perm
#check fun a b => (a : List ℕ).Perm (b : List ℕ)

#check List

#eval List.length ([] : List ℕ)
#check length_nil

example (k : ℕ) : 0 ≤ k := by exact Nat.zero_le k

example (k : ℕ) (h : k ≠ 0) : 0 < k := by exact Nat.zero_lt_of_ne_zero h

example (k m : ℕ) : k ≤ m ∨ m < k := le_or_gt k m

#check fun (k m : ℕ) => Or.inl (le_or_gt k m)
#check Or

example (p q : Prop) : p ∨ q → q ∨ p
  | Or.inl hp => Or.inr hp
  | Or.inr hq => Or.inl hq

--#check Finset.diff
#check Set.mem_diff

example (a b : ℕ) : a ≤ b ∨ b ≤ a := by exact Nat.le_total a b

-- hhints

--###############################
-- # Data structure

/- We have two conflicting desires. First, we want a structure for which
positive minimum, and gcd are easy to define, and for which basic properties
are already implemented. From this point of view, Finset is a good choice.

Second, we want to be easily able to evaluate simple examples. For this purpose, a list would be

-/
#check Finset.toList
#check Finset.gcd
#check Finset.gcd
#eval ({1,2,3,4} : Finset ℕ).gcd id

#eval ({1,2,3,4} : Finset ℕ).gcd id

#eval ({5,6,7,8} : Finset ℕ).gcd id
#eval ({5,6,7,8} : Finset ℕ).gcd (fun x => x - 2)


--#eval ({1,2,3,4} : Finset ℕ).val

--#eval ({1,2,3,4,0,1,0,3,3,1,0} : Finset ℕ)\{0}


#check Multiset.foldl min 0
#eval Multiset.foldl max 0 {2,3,1,2}

#check foldl min 0

--#eval (({2,3,1,2} : Finset ℕ)\{0})
--#eval Multiset.foldl min (Multiset.foldl max 0 ({2,3,1,2} : Finset ℕ))
-- (({2,3,1,2} : Finset ℕ)\{0})



--#eval ([1,2,3,4] : List ℕ).sort

--#check Finset.sort _ ({3,2,5} : Finset ℕ)
--#check Finset.sort

def pmin (P : Finset ℕ) := (P \ {0}).min.getD 0

#eval pmin {5,3,4,0}
#check Multiset.foldl_zero
#check Multiset.foldl
#check Multiset.foldl_cons
#check Multiset.foldl_add
#check Finset.min


#check Finset.mem_of_min
#check Finset.min_of_mem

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
lemma mem_posdiff : k ∈ P \ {0} ↔ k ∈ P ∧ k ≠ 0 := by exact mem_singdiff
-- pomocné: jinam; všechny instance mem_posdiff
--bez problému nahrazeny obecnou variantou mem_singdiff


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


-- zajimave pomocne lemma
lemma empty_minus_iff : ¬ (P \ {a}).Nonempty ↔ ∀ x ∈ P, x = a := by
   rw[Finset.Nonempty]; simp
-- Po porozumění definici Nonempty dokázáno simplifikací
/-   apply Iff.intro
   · intro emp x mem
     simp_all; cases eq_or_ne P ∅; all_goals simp_all
   · intro all
     simp; cases' eq_or_ne P ∅ with emp nemp;
     · simp[emp]
     · simp[nemp, eq_singleton_iff_nonempty_unique_mem]
       exact And.intro (nonempty_iff_ne_empty.mpr nemp) all
-/

-- je tato specializace k něčemu dobrá? Asi ne soudě podle mem_posdiff
lemma empty_pos_iff : ¬ (P \ {0}).Nonempty ↔ ∀ x ∈ P, x = 0 := by exact empty_minus_iff

-- propext je zajímavé
#check propext

/-
Podivat se jak funguje subst
lemma subst (eq: a ↔ b) (eq2: a ↔ c) : b ↔ c := by
replace eq2 : a = c := propext eq2
-- replace eq : a = b := propext eq
subst eq2 -/

#check Finset.mem_sdiff
#check Finset.not_mem_singleton
#check Exists

lemma nonempty_minus_iff : (P\{a}).Nonempty ↔ ∃ x ∈ P, x ≠ a := by
  rw[Finset.Nonempty]; simp only [mem_sdiff, Finset.mem_singleton]
-- trivialita po dlouhém boji
/-  have
  apply Iff.intro;
  intro nemp
  let ⟨x,mem⟩ := nemp
  exact fun x mem neq
  rcases with ⟨i1,i2⟩
  rw[Finset.Nonempty]
  --rw[Finset.mem_sdiff]
  have aux: x ∈ P \ {a} := by
    rw[Finset.mem_sdiff]

  · intro nonemp;
    -- have test: ∃ x, x ∈ P\{a} := by exact nonemp
    -- !! Nonempty je definičně existence
    rcases nonemp with ⟨x,eq⟩
    -- have ex := Finset.Nonempty.exists_mem nonemp
    use x
    simpa [Finset.notMem_singleton] using (mem_sdiff.mp eq)
  · intro ex;
    rcases ex with ⟨x,⟨mem,neq⟩⟩
    have
  -- aesop fails, i pokud empty_minus_iff je pridáno do aesopa
  -- divne
  /-  have aux: ¬ ¬ (P\{a}).Nonempty ↔ ¬ (∀ x ∈ P, x = a) :=
        not_iff_not.mpr empty_minus_iff
    simp only [not_forall, not_not] at aux;
   -/
-/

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

example (mem : p ∈ P) : P ≠ ∅ := by exact ne_empty_of_mem mem


--###############################
-- # Gcd

#check Finset.gcd
#check Finset.gcd_dvd
#check Nat.gcd
--#eval [6,12,15,0].gcd


#check Finset.gcd {1,2,3} (fun x => x)
#eval Finset.gcd {1,2,3} (fun x => x)
#eval Finset.gcd ({} : Finset ℕ) (fun x => x)

#eval Lean.Omega.IntList.gcd []
#eval Lean.Omega.IntList.gcd [6,12,15,0]

example (s : Finset ℕ) (n : ℕ) (mem : n ∈ s) :
    Finset.gcd s (fun x => x)  ∣ n := by exact Finset.gcd_dvd mem

example (s : List ℕ) (n : ℕ) (mem : n ∈ (toFinset s)) :
  Finset.gcd (toFinset s) (fun x => x)  ∣ n := by exact Finset.gcd_dvd mem

example (s t : Finset ℕ) (x : ℕ) : x ∈ s \ t ↔  x ∈ s ∧ x ∉  t := by exact mem_sdiff

example (S T : Finset ℕ) (ext : ∀ i, i ∈ S ↔ i ∈ T) : S = T := Finset.ext_iff.mpr ext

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

#check Iff.not pos_gcd_pos

/-
Copilot
example (a b : Prop) (h : ¬a ↔ b) : a ↔ ¬b := by
  simpa [not_not] using Iff.not h
-/

--###############################
-- # Period

--def Period {α: Type u} [DecidableEq α] (w : List α) (p : ℕ) : Bool
--  := w.isPrefixOf (take p w ++ w) && !(w == take p w ++ w)
-- def HasPeriod {α : Type u} [DecidableEq α] (w : List α) (p : ℕ) : Prop :=
--  w.isPrefixOf (take p w ++ w) && !(w == take p w ++ w)
def HasPeriod (w : List α) (p : ℕ) : Prop := w <+: (take p w ++ w) ∧ w ≠ [] ∧ p ≠ 0
instance {α : Type u} [DecidableEq α] (w : List α) (p : ℕ) : Decidable (w.HasPeriod p) := by
   rewrite[List.HasPeriod]
   exact inferInstance
-- can the type be general
-- mylna zamena prefixu za sufix a nahle je vse trivialni

lemma allProofsAreTheSame (P : Finset ℕ) (w : List ℕ) (p1 : w.HasPeriod (P.gcd id))
 (p2 : w.HasPeriod (P.gcd id)) : p1 = p2 := rfl

-- lemma period_nemp {α : Type u} [DecidableEq α] (w : List α) (p : ℕ)
--  (per: w.HasPeriod p) : w ≠ [] := by
--  simp_all[List.HasPeriod]
-- fukcni tvar
 -- fun x ↦ (x ▸ take_eq_nil_of_eq_nil x ▸ per.right) rfl

-- lemma period_pos {α : Type u} [DecidableEq α] (w : List α) (p : ℕ) (per: w.HasPeriod p) : p ≠ 0
-- := by   simp_all[List.HasPeriod]

 -- by intro zero;  exact (zero ▸ per.right) rfl

-- lemma has_period_strict_pref : w.HasPeriod p ↔ w <+: (take p w ++ w) ∧ w ≠ (take p w ++ w) := by
--  rw[List.HasPeriod]; simp_all; exact fun a => And.comm

-- #check fun (w : List ℕ) p => (∀ i, i < w.length - p → w[i] = w[i+p]?)

example (h : α) (t : List α) (w : List α)
  (h₁ : w = [])
  (h₂ : w[0]? = (h :: t)[0]?) : False := by
  rw [h₁] at h₂
  simp at h₂  -- simplifies w[0]? to none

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
         -- poradil Copilot, viz  example nad lemmatem
        let (hw :: tw) := w
        have hs0 : (h :: t)[0]? = (hw :: tw)[0]? := by
         have all0 := all 0 (Nat.zero_lt_succ t.length)
         simp_all
        have hs : h = hw := by simp at hs0; exact hs0
        have allt: ∀ i < t.length, t[i]? = tw[i]? := by
           intro j j_less
           have all1 := all (j+1)
           simp_all [getElem?_cons_succ]
        have IH := (prefix_iff_indeces t tw).mpr allt
        simp_all

example (u v w : List α) : u ++ v <+: u ++ w ↔ v <+: w := by exact prefix_append_right_inj u

-- lemma HasPeriod_iff_indeces (p : ℕ) (w : List α): (w.HasPeriod p) ↔
--  w ≠ [] ∧ p ≠ 0 ∧ (∀ i < w.length - p, w[i]? = w[i+p]?) := by
/- lemma HasPeriod_iff_indeces (p : ℕ) (w : List α) : (w.HasPeriod p) ↔
    (∀ i < w.length - p, w[i]? = w[i+p]?) := by exact hasPeriod_iff_getElem?

   apply Iff.intro;
   · simp[List.HasPeriod]; simp_all; intro pref nemp pos j len
     have i1: j < w.length := by omega
     have i2: j + p < w.length := by omega
     have min: p < w.length := by omega
     have e: j + p - (take p w).length = j := by
       simp_all[min_eq_left_of_lt]
     simp_all[getElem_append_right, IsPrefix.getElem pref, min_eq_left_of_lt]
   · intro lhs; let ⟨nemp,pos,all⟩ := lhs; simp_all;
     simp_all [List.HasPeriod]
     have drop: drop p w <+: w := by
      simp[prefix_iff_indeces]
      intro i leni
      have len : i+p < w.length := by omega
      simp_all[Nat.add_comm p i];
     rw [(@prefix_append_right_inj α (w.drop p) w (w.take p)).symm] at drop
     simp_all
-/

#check WellFoundedLT ℕ
#check WellFounded.induction
#check Nat.lt

#eval LT.lt 1 3

example : WellFoundedLT ℕ := by exact instWellFoundedLTNat


#check WellFounded.induction

lemma period_pref_drop (per : w.HasPeriod p) : drop p w <+: w := by
  rw [List.HasPeriod] at per
  have : take p w ++ drop p w <+: take p w ++ w := by
     rw[take_append_drop]; exact per
  exact (prefix_append_right_inj (take p w)).mp this


lemma HasPeriod_mod {α : Type u} [DecidableEq α] (p i : ℕ) (w : List α)
  (per : w.HasPeriod p) (less : i < w.length) : w[i]? = w[i%p]? := by
  by_cases p_zero: p = 0
  · rw [p_zero, Nat.mod_zero]
  · cases lt_or_ge i p with
    | inl small =>
      have eq : i%p = i := by exact Nat.mod_eq_of_lt small
      rw[eq]
    | inr large =>
      have len' : i - p < w.length := by omega
      have IH: w[i-p]? = w[(i-p) % p]? := HasPeriod_mod p (i-p) w per len'
      rw[hasPeriod_iff_getElem?] at per
      have minus: i - p < w.length - p := by omega
      have per' := per (i-p) minus
      simp [large, IH] at per'
      have mod : i % p = (i - p)%p := by exact Nat.mod_eq_sub_mod large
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
     have eq: (i+p) % p = i % p := by exact Nat.add_mod_right i p
     rw[mod1,eq, mod2]


example (a b : ℕ) (w : List α) (eq : a = b) : w[a]? = w[b]? := by exact congrArg (getElem? w) eq

/-
lemma period_factor_period (u v w : List α) (p: ℕ) (nemp: v ≠ [])
(per: (u++v++w).HasPeriod p) : v.HasPeriod p := by
 exact hasPeriod_factor_hasPeriod u v w p per
-/

#eval IsPrefix [1,2,1] [1,2,1,3]
#eval  [1,2,1] <+: [1,2,1,3]
#eval take 2 [1,2,3]
#eval  [1,2,1] <+: (take 2 [1,2,1]) ++ [1,2,1]
#eval  [1,2,1] ≠ (take 2 [1,2,1]) ++ [1,2,1]
#eval  [1,2,1] <+: (take 2 [1,2,1]) ++ [1,2,1]
--#eval Period [1,2,1] 2
#eval List.HasPeriod [1,2,1] 2
/-example (l : List ℕ) : min_of_list' l = foldl Nat.min (l.headD 0) l.tail :=
match l with
| [] => by exact rfl
| h :: tl => by
rewrite[min_of_list', headD, tail]
induction (length tl)
| nil => exact rfl
| cons h1 tl1 p =>
  rewrite[min_of_list'.loop]
  simp [foldl_append]
    apply?
  -/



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
       -- simp_all[pmin_pos, zero]
       -- tohle by blast uměl lusknutím prstů; tady se musí hodně kombinovat
       have i_zero : i = 0 := by
            simp_all; cases emp with all_goals simp_all
       simp[i_zero, redper, zero]
     · rw[redper]; simp_all; omega

-- Terminetion by reduction

lemma per_reduced_mem (per : p ∈ P) (large : pmin P < p) : p - pmin P ∈ (reduced P)\{0} := by
 --have nemp : P ≠ [] := by exact ne_nil_of_mem per
 simp [reduced, redper]
 apply And.intro
 · apply Exists.intro p;
   simp_all; intro contr; simp_all;
 · omega


#check Finset.sum

-- There is exactly the lemma we need, namely Finset.sum_lt_sum

example (a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by exact Nat.le_antisymm h1 h2
--example (m : ℕ) (all : ∀ p ∈ P, p = m) : P.gcd id = m := by exact?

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
   have p_id : (redper P) p = p := Nat.le_antisymm (le p p_mem) (not_ex p p_mem); clear le not_ex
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

example (a b : Prop) : (a ↔ b) ↔ (¬ a ↔ ¬ b) := by exact Iff.symm not_iff_not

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

  /- rw[reduced] at mem
  #check not_iff_not
  rw (occs := .pos [2]) [pmin_zero]
  apply Iff.intro
  · rewrite[pmin_zero]; intro empty nemp
    #check (empty_minus_iff P).mp empty
    simp at empty
    have mem := pmin_mem nemp
    simp[reduced] at mem; intro a a_mem
    simp [all_zero a a_mem]
  · simp[reduced]; intro all_zero;
    cases' eq_or_ne P []
    · simp_all only [pmin]
    · simp_all [if_pos rfl ▸ all_zero (pmin P) (pmin_mem_nemp P _)]
-/
-- ########################################
-- # Fine Wilf



--lemma aux (S : Finset ℕ) (f : ℕ → ℕ) : (image f S).sum id = S.sum f := by
--  refine sum_image' f ?_
-- not true if f is not injective each image is counted just once

#eval (Finset.image (fun x => x%2) {1,2,3,4}).sum id
#eval  ({1,2,3,4} : Finset ℕ).sum (fun x => x%2)

#check Finset.sum

#check Multiset.sum

example (S : Finset ℕ) (f : ℕ → ℕ) : (image f S).sum id ≤ S.sum f := by
   apply sum_image_le_of_nonneg; simp
 -- použití Loogle!
 /-  -- simp_all[image]
   --rw[(Finset.sum_val (image f S)).symm]
   --have aux: S.sum f = (Multiset.map f (S.val)).sum := by exact rfl
   have aux2:  ∑ x ∈ S, f x = S.sum f := by exact rfl
   have aux3: (Multiset.map f (S.val)).toFinset = image f S := by exact rfl
   --have aux4 : S.sum f = (image f S).sum (fun x => Multiset.count (Multiset.map f (S.val))
   have aux4: ((Multiset.map f (S.val)).toFinset).sum (fun x => Multiset.count x
    (Multiset.map f (S.val))*(id x)) = (Multiset.map id (Multiset.map f (S.val))).sum :=
    by exact Eq.symm (sum_multiset_map_count (Multiset.map f S.val) id)
   have aux5: (image f S).sum id = ∑ x ∈ (image f S), x := by rfl
   --have pokus: S.sum f = ∑ x ∈ image f S, Multiset.count x (Multiset.map f S.val) * x := by exact?
   rw[aux3] at aux4
   simp at aux4
   rw[aux2] at aux4
   rw[aux4.symm]
   rw[aux5]
   apply Multiset.sum_map_le_sum_map
   intro i mem
   --simp_all
   refine Nat.le_mul_of_pos_left i ?_
   apply Multiset.count_pos.mpr
   #check Eq.symm (sum_multiset_map_count (Multiset.map f S.val) id)
   #check Finset.sum_multiset_count_of_subset
   #check (Finset.sum_val (image f S)).symm
   simp_all
-/

#check Finset.sum_map_val
#check Finset.map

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


def FWlength (P : Finset ℕ) : ℕ :=
    if eq: pmin P = gcd P id then
        pmin P-1
    else
      (pmin P + max (pmin P-1) (FWlength (reduced P)))
termination_by P.sum id
decreasing_by
 exact reduce_decrease_sum eq


#check FWlength
#eval FWlength {5,7,8}
#eval FWlength {0}
#eval FWlength {}
#eval FWlength {9,13,17}


#eval List.range 5
#eval take 3 (range 5)
#eval 5 - 8
#eval drop 3 (range 5)
#eval length (drop 3 (range 5))

def takelen (n : ℕ) (w : List ℕ) := take n (w ++ (drop w.length (range n)))

@[simp]
lemma takelen_len (n : ℕ) (w : List ℕ) : (takelen n w).length = n := by
   simp_all [takelen]; exact le_add_tsub

@[simp]
lemma takelen_short (n : ℕ) (w : List ℕ) (short : w.length ≤ n) :
  takelen n w = w ++ (drop w.length (range n)) := by simp_all[takelen]

lemma interval_sing (n : ℕ) (pos : n ≠ 0) : drop (n-1) (range n) = [n-1] := by
  simp[(Nat.succ_pred_eq_of_ne_zero pos) ▸ @List.range_succ (n-1)]

--lemma takelen_minus_one (n : ℕ) (w : List ℕ) (len: w.length = n -1)
-- (pos: n ≠ 0) : takelen n w = w ++ [n-1] := by
-- simp_all[Nat.succ_pred_eq_of_ne_zero pos ▸ range_succ (n-1)]


#eval takelen 3 [0,1,1,3,5]
#eval takelen 5 [0,1,0]

def prepend (n : ℕ) (w : List ℕ) := takelen n w ++ w

#eval prepend 5 [0,1,2]

lemma prepend_len (n : ℕ) (w : List ℕ) : (prepend n w).length = w.length + n := by
   simp_all [takelen,prepend]; omega

def GFW (P : Finset ℕ) (k : ℕ) : List ℕ :=
 if pmin P = 0 then []
 else
   if k ≤ pmin P then range k
    else prepend (pmin P) (GFW (reduced P) (k-pmin P))

-- pokus o prechod na `P \ {0}.Nonempty` vede k ntnosti dokazovat terminovani

#eval GFW {2,3} 0
#eval GFW {2,5} 3
#eval GFW {5,7} 8
#eval GFW {5,7} 10

#check GFW

example (k : ℕ) (h1 : pmin P = 0) : GFW P k = [] := by
   simp [GFW, h1]

example (k : ℕ) (h1 : pmin P ≠ 0) (h2 : k ≤ pmin P) : GFW P k = List.range k := by
   simp_all [GFW]

example (k : ℕ) (h1 : pmin P ≠ 0) (h2 : ¬ k ≤ pmin P) :
  GFW P k = prepend (pmin P) (GFW (reduced P) (k-pmin P)) := by rw [GFW, if_neg h1, if_neg h2]

lemma GFW_length (P : Finset ℕ) (k : ℕ) (not_triv : pmin P ≠ 0) : length (GFW P k) = k := by
  -- have len := GFW_length (reduced P) (k - pmin P) fun x ↦ not_triv ((reduced_triv_iff P).mpr x)
  -- tady by termination neprošlo
  by_cases short : k ≤ pmin P
  · rw [GFW, if_neg not_triv, if_pos short]; simp
  · have not_triv' := fun x ↦ not_triv ((reduced_triv_iff).mpr x)
    have len := GFW_length (reduced P) (k - pmin P) not_triv'
    rw [GFW, if_neg not_triv, if_neg short, prepend_len]; omega
    -- termination provedeno samo

  /- hence drop: "GFW (reduced P) (k - pmin P) = drop (pmin P) (GFW P k)"
    unfolding prepend_def using takelen_len drop_pref by metis
  have "period (GFW P k) (pmin P)"
    using GFW_all_periods[OF _ pmin_mem[OF ‹pmin P ≠ 0›]
    ‹pmin P ≠ 0›, of k] ‹pmin P < k› by linarith
  then show ?thesis
    unfolding per_shift drop.
qed -/


--lemma GFW_nemp (k : ℕ) (pos: pmin P ≠ 0) : GFW P k ≠ [] := by

#check GFW_length

def FWword (P : Finset ℕ) : List ℕ := GFW P (FWlength P)

#eval FWlength {5,7}
#eval FWword {5,7}
#eval FWword {6,9}
#eval FWlength {45,105,130,141}
#eval FWlength {45,105,130,141}
#eval FWlength {5,141}
#eval FWword {5,130,141}
#eval GFW {5,130,141} 145


-- Lean has no native for intervals?

#eval drop 3 (range 5)

#check ∀ u v, u <+: v

example (k m : ℕ) : k ≤ m ∨ m < k := by exact le_or_gt k m

#eval take 3 (range 5)

example (l : List ℕ) : take l.length l = l := by exact take_length
example (u v : List ℕ) : take u.length (u++v) = u := by exact take_left

example (u : List ℕ) (p : ℕ) (long : u.length ≤ p) : take p u = u := by exact take_of_length_le long

example (a b : ℕ) : a < b ↔ ¬ b ≤ a := by exact lt_iff_not_ge

example (a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by exact Nat.le_antisymm h1 h2

example (a b c : List ℕ) : a ++ b ++ c = a ++ (b ++ c) :=  append_assoc a b c


lemma pref_extend {u v : List α} (w : List α) (pref : u <+: v) : u <+: v ++ w := by
 let ⟨t, ht⟩ := pref; rewrite[← ht]; simp

example (u v w : List α) : u ++ v ++ w = u ++ (v ++ w) := by exact append_assoc u v w

-- chybějící lemma pref_prolong
-- #check pref_prolong

lemma pref_prolong {u v w z : List α} (pref : u <+: w ++ z) (pref' : z <+: v) : u <+: w ++ v := by
  let ⟨t, ht⟩ := pref'; rewrite[← ht, ← append_assoc]
  exact pref_extend t pref

lemma take_split (u v : List α) (n : ℕ) (len : length u ≤ n) :
 take n (u ++ v) = u ++ take (n - length u) v := by
  simp [(Nat.add_sub_cancel' len) ▸ @take_add α (u ++ v) (length u) (n - length u)]

#check HasPeriod

example (P : a = b) : b = a :=  P.symm

#check Exists

/-
Frustrace: jak otocit rovnost pod existencí
 Copilot radí :

 example {α : Type*} {u w : List α} (h : ∃ t, u ++ t = w) :
  ∃ v, w = u ++ v :=
by
  rcases h with ⟨v, rfl⟩   -- unpack the ∃ to get a witness `v` and `u ++ v = w`
  use v                  -- now we need to exhibit the same `v`
  -- rfl (to ma Copilot navic)

 example {α : Type*} {u w : List α} (h : ∃ t, u ++ t = w) :
  ∃ v, w = u ++ v :=
h.imp (fun t pf => pf.symm)

 def swapSuffix {α : Type*} {u w : List α}
  (h : ∃ t, u ++ t = w) : ∃ v, w = u ++ v :=
  exists.elim h fun t eq => ⟨t, eq.symm⟩

 example {α : Type*} {u w : List α} (h : ∃ t, u ++ t = w) :
  ∃ v, w = u ++ v := by simpa using h  -- nefunguje


-/


-- ZAVERY

/- existential is of type Prop resulting from the type Exists, that is, it is of the form
   Exists.intro t p, where t is of type α and p of type (P t)

-/
example (u w : List α) (h : u <+: w) : ∃ v, w = u ++ v := by
 let ⟨t, eq⟩ := h
 exact Exists.intro t eq.symm

example (u w : List α) (pref : u <+: w) : ∃ v, w = u ++ v := by
 apply pref.elim; intro t eq
 exact ⟨t,eq.symm⟩

example (u w : List α) (h : u <+: w) : ∃ v, w = u ++ v :=
  match h with | ⟨t,eq⟩ => ⟨t,eq.symm⟩

example (u w : List α) (h : u <+: w) : ∃ v, w = u ++ v :=
  match h with | ⟨t,eq⟩ => Exists.intro t eq.symm

example (u w : List α) (pref : u <+: w) : ∃ v, u ++ v = w := by exact pref

-- =============================================================================

example (u v w : List α) (pref : u ++ v <+: u ++ w) : v <+: w := by
  exact (prefix_append_right_inj u).mp pref

example (v : List α) (len : v.length ≤ p) : take p v = v := by exact take_of_length_le len

#check take_append_of_le_length

lemma take_pref_of_le_length (v w : List α) (pref : v <+: w) (len : p ≤ v.length) :
  take p w = take p v := by
   let ⟨t,eq⟩ := pref;  nth_rw 1 [eq.symm]; simp [take_append_of_le_length, len]

--lemma period_prefix

lemma period_suffix_period (v w : List α) (suf : v <:+ w) (per : w.HasPeriod p) :
  v.HasPeriod p := by
   let ⟨u, eq⟩ := suf; simp_all [hasPeriod_factor_hasPeriod u v [] p]

lemma pref_prod_le (w : List α) (pref1 : u <+: v ++ w) (len : u.length ≤ v.length) :
  u <+: v := by exact (isPrefix_append_of_length len).mp pref1

example (v : List α) (pref : w <+: u ++ v) (len : w.length ≤ u.length) : w <+: u :=
 by exact  pref_prod_le _ pref len

example (u v w z : List α) (pref : w <+: u ++ v) (pref' : v <+: z) : w <+: u ++ z := by
  exact pref_prolong pref pref'

#check append_assoc

lemma periodicity_lemma_step (u v w : List α) :
 (u++w <+: u ++ (u++w) ∧ u++w <+: (u++v) ++ (u++w)) ↔ w <+: u ++ w ∧ w <+: v ++ w := by
   simp[prefix_append_right_inj u]; intro pref_u
   apply Iff.intro
   · --exact fun a => pref_prod_pref a pref_u
     intro pref_uv
     let ⟨s,eq⟩ := pref_u; rw[← eq, ← append_assoc] at pref_uv
     exact pref_prod_le _ pref_uv (by simp)
   · intro pref_v; exact  pref_prolong pref_v pref_u


-- (per1: (u++w).HasPeriod  u.length) (per2: (u++w).HasPeriod  (u.length+k))
lemma periods_drop (u w : List α) (k : ℕ) (per1 : (u ++ w).HasPeriod u.length)
  (per2 : (u ++ w).HasPeriod (u.length + k)) : w.HasPeriod k := by
    simp_all[List.HasPeriod]
    rw[take_append] at per2
    --rw[prefix_append_right_inj u] at per2
    have p: w <+: take k w ++ (u ++ w) := by
      have s0 : take (u.length + k) u = u := take_of_length_le (Nat.le_add_right u.length k)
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
   --have all_zero: ∀ x ∈ reduced P, x = 0 := empty_minus_iff.mp (pmin_zero.mp red_triv)
   -- exact all_zero q q_mem
 let m := pmin P; let Q := reduced P
 have P_nemp : (P \ {0}).Nonempty := by exact pmin_pos.mp pos
 have m_mem: pmin P ∈ (P \ {0}) := by exact pmin_mem.mpr P_nemp
 have per1 : w.HasPeriod m := by exact pers m m_mem
  --#check (reduced_mem_or P q q_pos).mp q_mem
 cases (reduced_mem_or q q_mem.2).mp q_mem' with -- min plus
 | inl min =>
   rewrite[min]
   exact period_suffix_period (drop (pmin P) w) w (drop_suffix (pmin P) w) per1
 | inr plus =>
   have per2: w.HasPeriod (q + (pmin P)) := by
     refine pers (q + pmin P) plus
   simp_all
   refine periods_drop (take m w) (drop m w) q ?per1 ?per2
     --have t: (take m w).length = m := by
     --   simp_all; exact Nat.le_of_succ_le long
     --have min: min m w.length = m := by exact min_eq_left_of_lt long
   · simp_all [take_append_drop m w, m, min_eq_left_of_lt long]
   · have sum: pmin P + q = q + pmin P := Nat.add_comm (pmin P) q
     simp_all [take_append_drop m w, m, min_eq_left_of_lt long]

@[simp]
lemma nemp_pos_len (w : List α) (nemp : w ≠ []) : w.length ≠ 0 := by
  intro zero; apply nemp; exact length_eq_zero_iff.mp zero

lemma all_long_periods (w : List α) (len : w.length ≤ m) (nemp : w ≠ []) : w.HasPeriod m := by
   have mpos: m ≠ 0 := by
     intro zero; apply nemp; simp_all [length_eq_zero_iff]
   rw[List.HasPeriod, take_of_length_le len]
   simp_all

#check take_of_length_le

--example (w: List α) (m : ℕ) (len: w.length ≤ m) : take m (w ++ u) = w := by

example {α : Type u_1} {l₁ l₂ : List α} (i : ℕ) :
  List.take (l₁.length + i) (l₁ ++ l₂) = l₁ ++ List.take i l₂ := by exact take_length_add_append i

lemma prefix_take_of_len_le {α} (w : List α) (m : ℕ) (u : List α) (len : w.length ≤ m) :
  w <+: take m (w ++ u) := by
   have t := @take_length_add_append α w u (m-w.length)
   simp_all

lemma prefix_extend {α} (u v w : List α) (pref : u <+: v) : u <+: v ++ w := by
  let ⟨t, eq⟩ := pref; rw[eq.symm]; simp


lemma period_prepend (w : List ℕ) (m : ℕ) (per : w.HasPeriod m) : (prepend m w).HasPeriod m := by
  rw [List.HasPeriod, prepend, takelen]; rw[List.HasPeriod] at per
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
   rw[List.HasPeriod,←takelen_take_add,prepend]; rw[List.HasPeriod] at per1'
   rw[List.HasPeriod] at per2;
   have per3 : w <+: takelen m w ++ w := by
    simp_all[prepend]
   have : takelen m w ++ w <+: takelen m w ++ take k w ++ (takelen m w ++ w) :=
     (((periodicity_lemma_step  (takelen m w) (take k w) w).mpr) (And.intro per3 per2)).2
   simp_all[append_assoc, prefix_append_right_inj]
  --simp_all [append_assoc, prefix_append_right_inj,
  -- (((periodicity_lemma_step  (takelen m w) (take k w) w).mpr) (And.intro per3 per2.1)).2]
  /-rw[append_assoc, prefix_append_right_inj] at aux
  simp_all
 -/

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

example (p : ℕ) (len : w.length ≤ p) : take p w = w := by exact take_of_length_le len
example (a b c : ℕ) (h1 : a ≤ b) (h2 : b < c) : a < c := by exact Nat.lt_of_le_of_lt h1 h2

example (k : ℕ) : (List.range k).length = k := by exact length_range

#check Nat.lt_trans

-- Lean poznal, že předpoklad pmin P ≠ 0 nebyl použit
lemma GFW_all_periods (P : Finset ℕ) (k p : ℕ) (per : p ∈ P \ {0}) :
  (GFW P k).HasPeriod  p := by
    let m := pmin P; let Q := reduced P;
    --let w := GFW P k; --let w' := GFW Q (k-m)
    have pmem := mem_singdiff.mp per
    have m_pos: m ≠ 0 := by exact mem_pmin_pos per
    -- fun x ↦ pos_per ((pmin_zero_iff P).mp x p per)
    -- by intro contr; exact pos_per ((m_def ▸ (pmin_zero_iff P)).mp contr p per)
--    have Q_pos: pmin Q ≠ 0 := fun x ↦ m_pos (((reduced_triv_iff P).mpr) x)
  --  have m_in_Q: m ∈ Q := (pos_min_reduced_mem P) m_pos
    cases (le_or_gt k m) with
    | inl short =>
       have k_le_p: k ≤ p := Nat.le_trans short (pmin_min per)
       rw[List.HasPeriod, GFW]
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
-- myslenka prevzata z Isabelly

#check FWlength
#check GFW

/-lemma pos_mem_reduced (p : ℕ) (mem: p ∈ P) (pos: p ≠ 0) (neq: p ≠ pmin P) :
p - pmin P ∈ reduced P ∧ p - pmin P ≠ 0 := by
  have le := ppos_min mem pos
  have pos' : p - pmin P ≠ 0 := by omega
  have mem' : p - pmin P ∈ reduced P := by
    apply (reduced_mem_or P (p - pmin P) pos').mpr; apply Or.intro_right; simp_all
  exact And.intro mem' pos'
-/

example (b : ℕ) : b ∣ 0 := by exact Nat.dvd_zero b

example (p : ℕ) (mem : p ∈ P) : P.gcd id ∣ p := by exact gcd_dvd mem

example (a b : ℕ) : (a = b) ↔ (a ∣ b) ∧ (b ∣ a) := by
  apply Iff.intro
  · intro eq; apply And.intro; all_goals simp[eq]
  · intro h; exact Nat.dvd_antisymm h.1 h.2

example (a : ℕ) : (fun x => x) a = (id a) := rfl

/-
 lemma aux_dedup (P : List ℕ) (f : ℕ → ℕ) : (map f P).dedup = map f P.dedup := by
 #check dedup_map_of_injective
 #check Function.Injective
 ...

lemma map_dedup_dedup (P : List ℕ) (f : ℕ → ℕ) : (map f P).dedup = (map f P.dedup).dedup := by
  induction P with
  | nil => simp
  | cons h t IH =>
      by_cases h_mem: h ∈ t
      · have fh_mem : f h ∈ map f t := by simp_all; use h
        simp_all
      · by_cases fh_mem : f h ∈ map f t
        all_goals simp_all
-- interesting exercise; but eventually not needed; made because of listGcd_toFinset
-/


/-lemma listGcd_map_toFinset (P : List ℕ) (f : ℕ → ℕ) : listGcd (map f P) = (toFinset P).gcd f := by
  induction P with
  | nil => simp[listGcd]
  | cons h t IH =>
       simp[listGcd, IH]; exact rfl
-/
/- simple by induction; after long effort trying to analyse the structure of Finset.gcd

  rw[gcd_Gcd, Gcd_of_list]
  simp[Finset.gcd]
  simp[Finset.fold]
  simp[aux_gcd_dedup]
  simp[map_dedup_dedup]
-/



/- We transform listGcd into gcd of the coresponding Finset
in order to be able to exploit known facts about gcd.
This is an opportunity to explore some inner workings of the data structure Finset.
Finset - Multiset - Setoid(??)
-/

/-lemma listGcd_reduced_toFinset (P : List ℕ): listGcd (reduced P) = (toFinset P).gcd
(fun x => if x = pmin P then x else x - pmin P) := by
  rw[reduced]
  exact listGcd_map_toFinset P _

#check Finset.image_val
#check Finset.image
#check Finset.gcd_eq_gcd_image

#check pmin_mem
-/

lemma reduced_gcd_eq (P : Finset ℕ) : (reduced P).gcd id = P.gcd (redper P) := by
    rw[reduced]
    exact Eq.symm gcd_eq_gcd_image

-- velmi podivné, že toto lemma neexituje
lemma nonempty_of_mem (P : Finset ℕ) (p : ℕ) (mem : p ∈ P) : P.Nonempty := by
  refine nonempty_iff_ne_empty.mpr ?_
  exact ne_empty_of_mem mem

example (S T : Finset ℕ) (e1 : ¬ S.Nonempty) (e2 : ¬ T.Nonempty) : S = T := by
   simp_all

lemma reduced_gcd : (reduced P).gcd id = P.gcd id := by
  -- lépe vyřešit prázdný případ?; zdá se, že neprázdnost je potřeba jen pro dvd1 v první větvi
  by_cases nontriv : (P \ {0}).Nonempty
  · refine dvd_antisymm ?div1 ?div2;
    · rw[reduced_gcd_eq]
      rw[gcd_pos_gcd]
      -- show  P.gcd (redper P) ∣ P.gcd id
      refine Finset.dvd_gcd ?g1
      -- by showing that P.gcd (redper P) divides every b from P
      -- and this is becasue P.gcd (redper P) divides both (pmin P) and b - (pmin P)
      -- since these are two elements of reduced P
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
        exact (Nat.dvd_sub_iff_left le dvd1).mp dvd2
    -- similarly, we show  P.gcd id ∣ P.gcd (redper P)
    -- by showing that P.gcd id divides every b from reduced P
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
  · -- prázdné množiny, jak efektivně
    rw[gcd_pos_gcd]; rw[@gcd_pos_gcd P]
    have zero: (P \ {0}) = ∅ := not_nonempty_iff_eq_empty.mp nontriv
    have red_triv : ¬(reduced P \ {0}).Nonempty :=
      pmin_zero.mp (reduced_triv_iff.mp ((pmin_zero).mpr nontriv))
      -- krkolomný řetěz ekvivalencí
    have red_zero : (reduced P \ {0}) = ∅ := not_nonempty_iff_eq_empty.mp red_triv
    rw[zero, red_zero]

/-  induction P with
  | nil => exact rfl
  | cons p P ih =>
      simp [reduced_hd, listGcd]
      cases' eq_or_ne P [] with singleton longer
      · have zero: pmin P = 0 := by simp_all
        rw[zero, ih]; simp
      · rw[ih]; clear ih
        cases' em (p ≤ pmin P) with min not_min
        · simp_all
        · -- have test: 0 ∣ 0 := by exact dvd_zero 0
          simp[not_min]
          have min_dvd : listGcd P ∣ pmin P := by ...
          simp_all
-/

/-
  have iff (b : ℕ) : (∀ x ∈ reduced P, x ≠ 0 → b ∣ x) ↔ (∀ x ∈ P, x ≠ 0 → b ∣ x) := by
    apply Iff.intro
    · intro h x mem pos
      cases' eq_or_ne x (pmin P) with min not_min
      · have mem': x ∈ reduced P := by
          simp_all[pos_min_reduced_mem P]
        exact h x mem' pos
      · have h1 := pos_mem_reduced P x mem pos not_min
        have h2 : pmin P ≤ x := ppos_min mem pos
        have div1 : b ∣ pmin P := by
          cases' eq_or_ne (pmin P) 0 with min_zero min_pos
          · rw[min_zero]; exact dvd_zero b
          · exact h _ (pos_min_reduced_mem _ min_pos) min_pos
        have div2: b ∣ x - pmin P := by
          apply h; exact h1.1; exact h1.2;
        exact (Nat.dvd_sub_iff_left h2 div1).mp div2
    · intro h x mem pos
      cases' (reduced_mem_or P x pos).mp mem with min plus
      · apply h; rw[min];
        apply pmin_mem; exact (min ▸ pos); exact pos;
      · have div1: b ∣ x + pmin P := by
          apply h; exact plus; simp_all
        have div2: b ∣ pmin P := by
          cases' eq_or_ne (pmin P) 0 with min_zero min_pos
          · rw[min_zero]; exact dvd_zero b
          · apply h; apply pmin_mem;
            exact min_pos; exact min_pos
        exact (Nat.dvd_add_iff_left div2).mpr div1
  have iff' (b : ℕ) : (∀ x ∈ reduced P, b ∣ x) ↔ (∀ x ∈ P, b ∣ x) := by ...
  exact?
 -/

example (a : ℕ) : a = 0 ∨ 0 < a := by exact Nat.eq_zero_or_pos a

example (a p : ℕ) (dvd : p ∣ a) (pos : a ≠ 0) : p ≠ 0 := by exact ne_zero_of_dvd_ne_zero pos dvd

lemma prepend_periods {α : Type u} [DecidableEq α] (p n : ℕ) (w : List α) (dvd : p ∣ n)
  (len : n ≤ w.length) (per : w.HasPeriod p) : (take n w ++ w).HasPeriod p := by
    by_cases zero: n = 0
    -- zapomenutý případ n = 0
    · simp_all
    · rw[HasPeriod_iff_mod];
      have mod_w : ∀ i < w.length, w[i]? = w[i % p]? := by
        exact fun i a => HasPeriod_mod p i w per a
      have per' := per; simp[HasPeriod_iff_mod] at per';
      -- have p_pos: 0 < p := Nat.zero_lt_of_ne_zero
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
            refine Nat.sub_mul_mod ?_
            rw[Nat.mul_div_cancel' dvd]
            simp_all
           exact calc
            (take n w ++ w)[j]? = w[j-n]? := by
              convert_to (take n w ++ w)[j]? = w[j-(take n w).length]?
              · simp_all
              refine getElem?_append_right ?_; simp_all
             _ = w[(j-n)%p]? := by refine mod_w (j-n) ?_; omega
             _ = w[j%p]? := by rw[j_mod]
      have p_le_n : p ≤ n := Nat.le_of_dvd (by omega) dvd
      have p_pos : p ≠ 0 := by exact ne_zero_of_dvd_ne_zero (by omega) dvd
      have less_mod: i%p < n + w.length := by
       have : i % p < p := Nat.mod_lt i (by omega); omega
      rw [mod_p i less_i, mod_p (i%p) less_mod, Nat.mod_mod]

/- příiš specifické? použito jen jednou
lemma pref_share_take {α : Type u} [DecidableEq α] (u v : List α) (q : ℕ) (pref: u <+: v)
(long: q ≤ u.length) : take q v = take q u := by
   let ⟨s,eq⟩ := pref; rw [eq.symm]; exact take_append_of_le_length long
-/


-- Lean: Možnost transformovat předpoklady i goaly průběžně

theorem multiperiodicity_lemma (P : Finset ℕ) (w : List ℕ) (len : FWlength P < w.length)
  (pers : ∀ p ∈ P \ {0}, w.HasPeriod p) (nemp : (P \ {0}).Nonempty) : w.HasPeriod (P.gcd id) := by
    let Q := reduced P; let m := pmin P; set d := P.gcd id; let w' := drop m w
    have gcd_pos: d ≠ 0 := by exact pos_gcd_pos.mpr nemp
    by_cases gcd_triv: d ∈ P
    · simp_all [d]
    · --have P_nemp: (P \ {0}).Nonempty := by exact nonempty_iff_ne_empty.mpr nemp
      have m_mem: m ∈ (P \ {0}) := by exact pmin_mem.mpr nemp
      have not_gcd: m ≠ d := by intro; simp_all
      have m_pos: m ≠ 0 := by exact pmin_pos.mpr nemp
      have m_le: m ≤ FWlength P := by
        -- have neq: pmin P ≠ P.gcd id := by simp_all[m,d]
        rw [FWlength]; simp_all[m,d] -- potreba pridat m d do simp_all
      have m_less : m < w.length := by omega
      have fwl: FWlength P = m + max (m-1) (FWlength Q) := by
          simp_all [m,d,Q]; rw [FWlength]; simp [not_gcd]
      --have long: m + m ≤ w.length := by omega
      have gcd_Q: Q.gcd id = d := by exact reduced_gcd
      have Q_nemp: (Q\{0}).Nonempty := by
        rw[pos_gcd_pos.symm, gcd_Q]; simpa
        /- results from:
          -- aesop fails
          have aux : Q.gcd id ≠ 0 := by aesop
          have aux1 : (Q\{0}) ≠ ∅ := by aesop
          -- aesop fails, timeout
          -- exact fails, timeout
          exact Finset.nonempty_of_ne_empty aux1
        -/
      have IH: w'.HasPeriod d := by
        rw[←gcd_Q]
        refine multiperiodicity_lemma Q w' ?len' ?all_pers' Q_nemp
        -- FWlength Q < w'.length
        · exact List.lt_length_drop (by omega)
        -- ∀ q ∈ Q, q ≠ 0 → w.HasPeriod' q
        · intro q q_mem
          simp [w']; exact periods_reduce_periods w m_less pers q q_mem

      have m_ne_d : m ≠ d := by simp_all
      have w'_len: m ≤ w'.length := by
        rw[FWlength] at len
        simp [m_ne_d, m, d] at len
        -- Jak civilizovaně zabalit let ?
        --have m_def: m = pmin P := by simp[m]
        --rw[m_def.symm] at len
        unfold w'; rw[length_drop]
        omega
        --have (drop m w).length
      have w_eq: take m w' ++ w' = w := by
        unfold w'
        have per_m: w.HasPeriod m := by exact pers m m_mem
        rw[List.HasPeriod] at per_m
        have drop_per : drop m w <+: w := by
          simpa [take_append_drop, per_m] using @prefix_append_right_inj ℕ (drop m w) w (take m w)
        have take_after_drop : take m (drop m w) = take m w := by
          let ⟨s,eq⟩ := drop_per;
          have goal: take m (drop m w ++ s) = take m (drop m w) := by
            exact take_append_of_le_length w'_len
          rw [eq] at goal; exact goal.symm
          -- alternativně řešeno lemmatem pref_share_take
        rw[take_after_drop]
        exact take_append_drop m w
      -- #check w_eq ▸ prepend_periods d m w'
      refine (w_eq ▸ prepend_periods d m w' ?_ ?_ IH)
      · exact gcd_dvd (mem_singdiff.mp m_mem).1
      · exact w'_len
    termination_by P.sum id
    decreasing_by
      exact reduce_decrease_sum not_gcd

example (u v w : List ℕ) : (u ++ v) ++ w = u ++ (v ++ w) := by exact append_assoc u v w
example (u : List ℕ) : u ++ [] = u := by exact append_nil u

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

#check getElem_concat_length
example {α : Type u_1} {l : List α} {a : α} {i : ℕ} (h : i = l.length)
 (w : i < (l ++ [a]).length) : (l ++ [a])[i] = a := by exact getElem_concat_length h w

/- without the additional assumptions, which is logically superfluous,
 the very expression (l ++ [a])[i] is not valid -/
-- example {α : Type u_1} {l : List α} {a : α} {i : ℕ} (h : i = l.length)  : (l ++ [a])[i] = a :=

example (k : ℕ) : 2*k = k + k := by exact Nat.two_mul k

#eval range' 5 3

/-lemma GFW_gap (k : ℕ) (k_ge : pmin P ≤ k) (k_le : k ≤ 2*(pmin P)) :
GFW P k = GFW (reduced P) (k - pmin P) ++ (range' (k-pmin P) (k-pmin P)) ++ GFW (reduced P)
(k - pmin P) := by sorry
-/

/-
Characterization of new letters added when a word is prepended with its "prefix" longer
than the word itself (see `takelen` and `prepend`)
-/

example (a : ℕ) : ¬ a < 0 := by exact Nat.not_lt_zero a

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

    --have i_less : i < k - m := by

    /-
    have aux : k - m < m := by
        have le: k - m ≤ i%m := by simp_all
        have less: i%m < m := Nat.mod_lt i (pos_of_ne_zero m_ne_zero)
        exact Nat.lt_of_le_of_lt le less
    -/

    have i_less_m : i < m := by
      -- obtizne podobne jako v Isabelle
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


      /-_ =  (w' ++ drop w'.length (List.range m))[i]? := by
          rw[takelen_short m w']
          have : w'.length ≤ i%m := by omega
          omega
        _ = (drop w'.length (List.range m))[i - w'.length]? := by
          refine List.getElem?_append_right i_new
        _ = i := by
          simp_all[m]
        -/


theorem FW_length_correct (P : Finset ℕ) (ntriv : pmin P ≠ P.gcd id) :
  ¬ (GFW P (FWlength P)).HasPeriod (P.gcd id) := by
   let m:= pmin P; let d:= P.gcd id; let Q:= reduced P; let w:= GFW P (FWlength P)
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
      have gcd_1: P.gcd id = 1 := by exact Nat.eq_one_of_dvd_one dvd
      unfold m at m_1; rw[m_1,gcd_1] at ntriv; exact ntriv rfl
   have Q_m_pos: pmin Q ≠ 0 := by exact reduced_nontriv_iff.mp m_pos
     -- reduced_triv_iff: takto přímočará věta je pro exact daleko
   have d_pos: d ≠ 0 := by exact pos_gcd_pos.mpr nemp
   --have Q_pmin_le: pmin Q ≤ m := by ...
   have d_le_m: d ≤ m := by
     refine (Nat.le_of_dvd ?_ (gcd_dvd m_mem)); omega


   have len_step: FWlength P = m + max (m-1) (FWlength Q) := by
      rw[FWlength]; simp_all; exact rfl
   -- simplifikace definic je ucinna

   have len1: FWlength Q < FWlength P := by omega
   have len2: ¬ FWlength P ≤ m := by omega
   -- tato pomocna lemmata z Isabelly okamzite

   have fw_step: w = prepend m (GFW Q (FWlength P - m)) := by
     unfold w; rw(config := {occs := .pos [1]})[GFW]
     rw[if_neg];
     · rw[if_neg]; exact len2;
     · exact m_pos
     -- velmi podivne rewrite

   by_cases optimal: m - 1 ≤ FWlength Q -- with optimal middle
   · intro d_per
     have fwlen: FWlength Q = FWlength P - m := by omega
     have nemp_step: GFW Q (FWlength Q) ≠ [] := by
       intro nil; rw[eq_nil_iff_length_eq_zero] at nil
       rw[GFW_length Q (FWlength Q) Q_m_pos] at nil
       omega
     --#check fwlen
     rw[fwlen.symm] at fw_step; -- Isabellí gfw
     have per_red: (GFW Q (FWlength Q)).HasPeriod (Q.gcd id) := by
       --- důležitý krok pro indukci
       unfold Q; rw[reduced_gcd]
       rw[prepend] at fw_step
       /-#check hasPeriod_factor_hasPeriod
       (takelen m (GFW Q (FWlength Q))) (GFW Q (FWlength Q)) [] d -/
       refine hasPeriod_factor_hasPeriod (takelen m (GFW Q (FWlength Q)))
          (GFW Q (FWlength Q)) [] d ?_
       rw[←fw_step, append_nil]; exact d_per
     --have test: Q.gcd id = P.gcd id := by exact reduced_gcd
     have Q_triv: pmin Q = Q.gcd id := by
       by_contra Q_ntriv
       exact (FW_length_correct Q Q_ntriv) per_red
     --#check reduced_gcd
     --#check FW_length_correct Q
     have fw_Q_len: FWlength Q = d - 1 := by
        rw[FWlength]; simp[Q_triv, d]; rw[reduced_gcd]
     omega
   · have fw_len : FWlength P - m = m - 1 := by omega
     have len : (GFW Q (m-1)).length = m-1 := by exact GFW_length Q (m - 1) Q_m_pos
     have len_le : (GFW Q (m - 1)).length ≤ m := by
        simp[GFW_length Q (m - 1) Q_m_pos]
     --have drop_range: drop (m - 1) (List.range m) = [m-1] := by exact interval_sing m m_pos
     have fw : w = GFW Q (m-1)++[m-1]++GFW Q (m-1) := by
        rw[prepend, fw_len] at fw_step
        --#check takelen_short m (GFW Q (m-1)) len_le
        rw[takelen_short m (GFW Q (m-1)) len_le, len, interval_sing m m_pos] at fw_step
        exact fw_step

     /- A natural vice of formalization is piling auxiliary claims that will eventually, somehow,
     yield the result. The resulting proof is then unusable and hard to maintain -/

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
          -- have test: d-1 < (GFW Q (m-1)).length := by ...
          /- Lean to ví díky nějaké interní porceduře, která se ukáže při pokusu by exact?,
          ale neumí to explikovat;-/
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
    #check getElem?_eq_getElem
    #check w[i]
    #check w[i]?
    have : w[i]? = w[i] := by exact getElem?_eq_getElem i_in_w
    /- this is NOT unwrapping the Option. Rather the opposite: it takes the safe w[i]
    (its correctness being proved) and wraps it into Option.
    `w[i]?` can never be "replaced" with `w[i]` in `eq`. They even have different types.
     We can prove that `w[i]?` coerces to `w[i]`, but that does not transform the equality unless
     we use injectivity of such a coercion. -/

    rw[getElem?_eq_getElem j_in_w, getElem?_eq_getElem i_in_w] at eq
    /- now we have eq : some w[i] = some w[j], where w[i] and w[j] are desired ones.
    But we only know that they are the some AFTER wrapping. We therefore need -/
    rw[Option.some_inj] at eq
    -- Done!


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
    · --have u'_len_minus : u'.length = u.length - m := by exact length_drop
      by_cases w'_le: (w'.length) ≤ (i % m)  -- special ordinary
      -- `w[i%m]` is a "new" letter
      · have new_letter : w[i] = i ∧ i%m = i := by
          apply GFW_new_letters u.length i (by omega)
          exact w'_le

      -- then also `w[i%m]` is a "new" letter
        have j_special: w'.length ≤ j % m := by
          by_contra j_mod_small; simp at j_mod_small
          have j_in_gfw: j%m < w.length := by omega --jak pomocí simpu??
            -- simpa[w_len,w'_len] using j_mod_small
          have j_old: w[j] < k-m := by
            exact GFW_old_letters u.length j (by omega) j_in_w j_mod_small
          have i_old: w[i] < k-m := by
              rwa[eq]
          have sed_contra : k-m ≤ w[i] := (new_letter.1.symm ▸ (new_letter.2 ▸ (w'_len ▸ w'_le)))
          exact not_le_of_gt i_old sed_contra -- or just omega, even without sed_contra

        have new_letter_j : w[j] = j ∧ j%m = j := by
          apply GFW_new_letters u.length j (by omega)
          exact j_special

        have : i = j := by omega
        /- simple rw[this] fails, because it should be applied even to the proof that `i`
        is in the domain; `getElem_congr` is crucial -/
        exact getElem_congr rfl this i_in_u -- the case `special` concluded

        -- now `i` is not special, therefore also `j` is not special
      · have ordinary: (i % m) < (w'.length) := by omega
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


        -- have u_mod_m: ∀ i < u.length, u[i]? = u[i % m]? := ((HasPeriod_iff_mod m u).mp u_per_m)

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
        -- lemma, ze redukovane slovo je prefix; v Isabelle je

        have Q_nemp: (Q\{0}).Nonempty := by exact pmin_pos.mp Q_m_ne_zero

        have IH  (h : w'[i%m]? = w'[j%m]?) : u'[i%m] = u'[j%m] := by
          have eq1: w'[i%m]? = (GFW Q u'.length)[i % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (i % m)
          have eq2: w'[j%m]? = (GFW Q u'.length)[j % m]? := by
            exact congrFun (congrArg getElem? (congrArg (GFW Q) (id (Eq.symm u'_len)))) (j % m)
          rw[eq1,eq2] at h
          have u_len_decreases: u'.length < u.length := by omega
          exact (FW_maximal_alphabet Q u' (i%m) (j%m) u'_all_pers Q_nemp i_mod_in_u' j_mod_in_u') h
          --#check FW_maximal_alphabet Q u' (i%m) (j%m) u'_all_pers Q_nemp i_mod_in_u' j_mod_in_u'

        /- sorry
          exact calc
              w'[i%m] = w[i%m] := by exact IsPrefix.getElem w'_pref i_mod_in_w' -- prefix
              -       = w[i] := by exact?
          #check ((HasPeriod_iff_mod m w').mp w'_per_m).2.2
        -/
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

-- zbavit se aux

#min_imports
