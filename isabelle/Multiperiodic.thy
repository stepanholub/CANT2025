theory Multiperiodic
  imports CoWBasic

begin

section ‹Positive minimum of a list›

fun pos_min :: "nat ⇒ nat ⇒ nat"  where 
  "pos_min a 0 = a"
| "pos_min 0 (Suc a) = Suc a"
| "pos_min (Suc a) (Suc b) = min (Suc a) (Suc b)"

lemma pos_min_zero_iff: "pos_min a b = 0 ⟷ a = 0 ∧ b = 0"
  by (cases b, simp, cases a, simp_all)   

lemma pos_min_or: "pos_min a b = a ∨ pos_min a b = b"
  by (cases b, simp, cases a, simp, simp, force)

fun pmin :: "nat list ⇒ nat" where
  "pmin [] = 0"
|"pmin (h # t) = pos_min h (pmin t)"

lemma pmin_zero_iff: "pmin P = 0 ⟷ (∀ x ∈ set P. x = 0)"
  by (rule, induct P,simp_all add: pos_min_zero_iff) (induct P, auto)

lemma pmin_zero_iff_alt: "pmin P = 0 ⟷ (∀ x ∈ set P. x = 0)"
proof 
  show "pmin P = 0 ⟹ ∀x∈set P. x = 0"
  proof (induct P)
    case Nil
    then show ?case 
      by simp
  next
    case (Cons a P)
    then show ?case
      using pos_min_zero_iff by fastforce 
  qed
  show " ∀x∈set P. x = 0 ⟹ pmin P = 0 "   
  proof (induct P)   
    case Nil
    then show ?case 
      by simp
  next
    case (Cons a P)
    then show ?case
      by auto
  qed
qed

theorem ppos_min: assumes "p ≠ 0" "p ∈ (set P)" 
  shows "pmin P ≤ p"
  using assms
proof (induction P, force)
  case (Cons a P)
  show ?case 
  proof (rule disjE[OF set_ConsD[OF ‹p ∈ set (a#P)›]])
    assume "p = a"
    show "pmin (a # P) ≤ p"
      unfolding pmin.simps ‹p = a› 
      by (cases "pmin P", simp, cases a, use  ‹p ≠ 0› ‹p = a› in blast) auto 
  next
    assume "p ∈ set P"
    show "pmin (a # P) ≤ p"
      unfolding pmin.simps
      by (rule pos_min.cases[of "(a,pmin P)"]) 
        (use Cons.IH ‹p ≠ 0› ‹p ∈ set P› pmin_zero_iff in simp_all)
  qed
qed

lemma pmin_mem: "pmin P ≠ 0 ⟹ pmin P ∈ set  P"
proof (induction P, force)
  case (Cons a P)
  show ?case 
  proof (cases rule: disjE[OF pos_min_or], force)
    assume c: "pos_min a (pmin P) = pmin P"
    hence "pmin P ≠ 0"
      using Cons.prems pmin.simps(2)[of a P] by force
    from Cons.IH[OF this]
    show "pmin (a#P) ∈ set (a # P)"
      using c by simp
  qed
qed

lemma pmin_mem_emp:  "P ≠ [] ⟹ pmin P ∈ set  P"
  using pmin_mem pmin_zero_iff hd_in_set by metis 

lemma gcd_zero_iff: "Gcd (set P) = 0 ⟷ pmin P = 0"
  unfolding pmin_zero_iff Gcd_0_iff by blast

section ‹Reduced periods›

definition reduced :: "nat list ⇒ nat list" where
  "reduced P  ≡ map (λ x. (if x = pmin P then x else x - pmin P)) P"

lemma pos_min_reduced_mem: assumes "pmin P ≠ 0" 
  shows "pmin P ∈ set (reduced P)"
proof-
  have "P ≠ []"
    using assms pmin.simps(1) by blast
  show ?thesis
    using assms pmin_mem[OF ‹pmin P ≠ 0›] 
    unfolding reduced_def Let_def 
    by simp
qed


lemma reduced_memE: assumes "P ≠ []" "k ∈ set(reduced P)"
  obtains "k = pmin P" | "k + pmin P ∈ set P"
proof (cases "k = pmin P ∨ k  = 0", use pmin_mem_emp[OF ‹P ≠ []›] in  force)
  assume a: "¬ (k = pmin P ∨ k = 0)"
  then obtain n where "n ∈ set P" "k = n - pmin P"
    using assms unfolding reduced_def by auto
  then show thesis
    using a that unfolding ‹k = n - pmin P› by simp
qed     

lemma pos_mem_reduced:  assumes "x ∈ set P" "x ≠ 0" "x ≠ pmin P"
  shows "x - pmin P ∈ set (reduced P)" "x -pmin P ≠ 0"
  unfolding reduced_def using ppos_min[OF ‹x ≠ 0› ‹x ∈ set P›] assms by fastforce+ 

lemma Gcd_remove0: "Gcd M = Gcd (M - {0 :: 'a :: semiring_Gcd})" 
proof-
  have "(∀ m ∈ M. b dvd m) ⟷ (∀ m ∈ (M - {0}). b dvd m)" for b
    by blast
  thus ?thesis
    unfolding Gcd_Lcm by force
qed   

theorem pos_monotone_list: assumes all: "∀ x ∈ set P. x = 0 ∨ x = n"
  shows "pmin P = Gcd (set P) ∧ (Gcd (set P) = 0 ∨ Gcd (set P) = n)" 
  using assms
proof (induction P)
  case Nil
  then show ?case  by simp
next
  case (Cons a P)
  show ?case 
  proof
    have "∀x∈set P. x = 0 ∨ x = n" and a_or: "a = 0 ∨ a = n"
      by (simp_all add: Cons.prems)
    from Cons.IH[OF this(1)] 
    have IH1: "pmin P = Gcd (set P)" and IH2: "Gcd (set P) = 0 ∨ Gcd (set P) = n"
      by blast+
    show "Gcd (set (a # P)) = 0 ∨ Gcd (set (a # P)) = n"
      unfolding set_simps(2) Gcd_insert using a_or IH2 by fastforce 
    show"pmin (a # P) = Gcd (set (a # P))"
      unfolding pmin.simps(2) Gcd_insert set_simps(2) 
    proof- 
      show "pos_min a (pmin P) = gcd a (Gcd (set P))"  
      proof (rule disjE[OF a_or])
        assume "a = 0"
        then show ?thesis
          using IH1 gcd_0_left_nat pos_min_or pos_min_zero_iff by metis 
      next
        assume "a = n"
        show ?thesis
        proof (rule disjE[OF IH2])
          assume "Gcd (set P) = 0" 
          show ?thesis 
            unfolding IH1 ‹Gcd (set P) = 0› ‹a = n› by simp
        next 
          assume "Gcd (set P) = n" 
          show ?thesis 
            unfolding IH1 ‹Gcd (set P) = n› ‹a = n›
            using pos_min_or by auto
        qed
      qed
    qed
  qed
qed

lemma subtract_list_sum_le:
  assumes "m ≠ (0 :: nat)"
  shows "sum_list (map (λ x. if x = m then x else x - m) P) ≤ sum_list P"
  by (induct P) force+

lemma subtract_list_sum_less:
  assumes "m ≠ (0 :: nat)" and notall: "¬ (∀ x ∈ set P. x = 0 ∨ x = m)"
  shows "sum_list (map (λ x. if x = m then x else x - m) P) < sum_list P"
  using assms
proof(induction P, force)
  case (Cons a P)
  show ?case
  proof (cases "a = 0 ∨ a = m")
    assume "a = 0 ∨ a = m"
    hence prem: "¬ (∀x∈set P. x = 0 ∨ x = m)"
      using Cons.prems(2) by simp
    show ?case
      unfolding sum_list.Cons list.map(2)       
      by (rule add_le_less_mono[OF _ Cons.IH[OF Cons.prems(1) prem]]) (simp add: prem) 
  next
    assume "¬ (a = 0 ∨ a = m)"
    hence "(if a = m then a else a - m) < a"
      using ‹m ≠ 0› by simp
    thus ?case
      unfolding sum_list.Cons list.map(2)  using Cons.IH[OF Cons.prems(1)] 
      using subtract_list_sum_le[OF ‹m ≠ 0›, of P] by force
  qed
qed

lemma reduced_decrease: assumes not_gcd: "pmin P ≠ Gcd (set P)"
  shows "sum_list (reduced P) < sum_list P"
proof-
  have pos: "pmin P ≠ 0"
  proof
    assume "pmin P = 0" 
    hence "x = 0" if "x ∈ set P" for x
      by (simp add: pmin_zero_iff that)
    thus False
      using not_gcd pos_monotone_list by auto
  qed
  have monotone: "¬ (∀ x ∈ set P. x = 0 ∨ x = n)" for n
    using not_gcd pos_monotone_list by force
  show "sum_list (reduced P) < sum_list P"
    unfolding reduced_def Let_def
    by (simp add: monotone pos subtract_list_sum_less)
qed

lemma reduced_triv_iff: "pmin P = 0 ⟷ pmin (reduced P) = 0"
proof  
  assume "pmin P = 0" 
  then show  "pmin (reduced P) = 0"
    unfolding pmin_zero_iff reduced_def
    using ‹pmin P = 0› by force 
next
  assume "pmin (reduced P) = 0"
  then have all_zero: "(if a = pmin P then a else a - pmin P) = 0" if "a ∈ (set P)" for a 
    using that unfolding pmin_zero_iff reduced_def
      Let_def set_map by blast
  show  "pmin P = 0"
    by (cases "P = []", force, use all_zero pmin_mem in metis)
qed          

lemma reduce_list_Gcd: "Gcd (set (reduced P)) = Gcd (set P)"
proof-
  have  "(∀x ∈ set (reduced P). b dvd x) ⟷ (∀x ∈ set P. b dvd x)"  for b
    unfolding Ball_def 
  proof
    assume all: "∀x. x ∈ set (reduced P) ⟶ b dvd x"
    show "∀x. x ∈ set P ⟶ b dvd x"
    proof (rule, rule)
      fix x assume "x ∈ set P"
      show "b dvd x"
      proof (cases "x = 0", simp, cases "x = pmin P")
        assume "x ≠ 0" "x = pmin P"
        hence "x ∈ set (reduced P) - {0}"
          using ‹x ≠ 0› pos_min_reduced_mem by auto 
        thus "b dvd x"
          using all by blast
      next
        assume "x ≠ 0" "x ≠ pmin P"
        with ppos_min[OF ‹x ≠ 0› ‹x ∈ set P›]
        have "x - pmin P ∈ set (reduced P) - {0}"
          using pos_mem_reduced[OF ‹x ∈ set P› ‹x ≠ 0›] 
          unfolding reduced_def using ‹x ∈ set P› by blast
        hence "b dvd x - pmin P"
          using all by blast
        have "b dvd pmin P"
          using all pos_min_reduced_mem[of P] gcd_nat.extremum[of b] 
          by (cases "pmin P = 0") simp_all
        thus "b dvd x"
          using ‹b dvd x - pmin P› ‹pmin P ≤ x› dvd_diffD by blast  
      qed
    qed
  next
    assume all: "∀x. x ∈ set P ⟶ b dvd x"
    show "∀x. x ∈ set (reduced P) ⟶ b dvd x"
    proof (cases "P = []", simp add: reduced_def, rule, rule) 
      fix x assume "P ≠ []" and a: "x ∈ set (reduced P)"
      show "b dvd x"
      proof (cases "x = 0", simp, rule reduced_memE[OF ‹P ≠ []› a])
        assume "x ≠ 0"  "x = pmin P"
        hence "x ∈ set P"
          using ‹x ≠ 0› pmin.simps(1) pmin_mem by metis  
        thus "b dvd x"
          using all by blast
      next
        assume "x + pmin P ∈ set P"
        hence "b dvd x + pmin P" "P ≠ []"
          using all by fastforce+
        have "b dvd pmin P"
          by (cases "pmin P = 0", force) (use all pmin_mem in simp)
        thus "b dvd x"
          using ‹b dvd x + pmin P›
          by (simp add: dvd_add_left_iff)   
      qed
    qed
  qed
  thus "Gcd (set (reduced P)) = Gcd (set P)"
    unfolding  Gcd_Lcm by presburger
qed

section ‹Prepend›

definition takelen :: "nat ⇒ nat list ⇒ nat list" where 
  "takelen n w ≡ take n (w ⋅ [❙|w❙|..<n])"

lemma takelen_len[simp]: "❙|takelen n w❙| = n"
  by (simp add: takelen_def)

lemma takelen_short: "❙|w❙| ≤ n ⟹ takelen n w = w ⋅ [❙|w❙|..<n]"
  by (simp add: takelen_def) 

lemma interval_sing:  "n ≠ 0 ⟹ [n-1..<n] = [n-1]"
  using upt_Suc_append[of "n-1" "n-1"] by simp

lemmas takelen_long[simp] = short_take_append

definition prepend :: "nat ⇒ nat list ⇒ nat list" where
  "prepend n w = takelen n w ⋅ w"

lemma prepend_len[simp]: "❙|prepend n w❙| = n + ❙|w❙|"
  unfolding prepend_def by simp

lemma takelen_take_add: "takelen m w ⋅ take k w = take (m + k) (prepend m w)"
  unfolding take_add prepend_def using refl[of "takelen m w ⋅ w", unfolded append_eq_conv_conj]  unfolding takelen_len[of m w]  by argo

section ‹Inductive properties of periods›

lemma per_lemma_step:
  fixes u v w :: "'a list"
  defines "w' ≡ u ⋅ w" and "v' ≡ u ⋅ v"
  shows "w' ≤p u ⋅ w' ∧ w' ≤p v' ⋅ w' ⟷  w ≤p u ⋅ w ∧ w ≤p v ⋅ w"
proof
  assume a1: "w ≤p u ⋅ w ∧ w ≤p v ⋅ w"
  show "w' ≤p u ⋅ w' ∧ w' ≤p v' ⋅ w'"
    unfolding w'_def v'_def
  proof
    show "u ⋅ w ≤p u ⋅ u ⋅ w"
      unfolding pref_cancel_conv using a1 by blast
    show "u ⋅ w ≤p (u ⋅ v) ⋅ u ⋅ w"
      unfolding pref_cancel_conv 
      using a1 pref_prolong[of w v w "u ⋅ w"] by force 
  qed 
next
  assume a2: "w' ≤p u ⋅ w' ∧ w' ≤p v' ⋅ w'"
  hence "w ≤p u ⋅ w" "w ≤p v ⋅ w'"
    unfolding w'_def v'_def
    by force+
  then show "w ≤p u ⋅ w ∧ w ≤p v ⋅ w"
    unfolding w'_def
    using pref_prod_pref by blast
qed

lemma periods_drop:
  assumes 
    pers: "period (u ⋅ w) ❙|u❙|" "period (u ⋅ w) (❙|u❙| + k)"
  shows "period w k"
  unfolding period_def
proof (rule iffD1[OF per_lemma_step conjI, THEN conjunct2])
  show "u ⋅ w ≤p u ⋅ u ⋅ w"
    using pers(1)[unfolded period_def] by simp
  show "u ⋅ w ≤p (u ⋅ take k w) ⋅ u ⋅ w"
    using pers(2)[unfolded period_def take_add] by auto
qed  

lemma period_prepend:  
  assumes  "period w m" 
  shows "period (prepend m w) m"
  by (rule disjE[OF linear, of m "❙|w❙|"]) (use assms prepend_def takelen_def in simp_all)

lemma periods_prepend:  
  assumes  pers: "period w m" "period w k"
  shows "period (prepend m w) (m + k)"
proof-
  have "w ≤p takelen m w ⋅  w"
    using period_prepend[OF pers(1)] unfolding prepend_def by simp
  then show ?thesis
    unfolding period_def takelen_take_add[symmetric] unfolding prepend_def 
    using per_lemma_step[of "takelen m w" w, folded period_def] pers(2)[unfolded period_def]
    by blast
qed

lemma periods_reduce_periods: 
  assumes pers: "∀ p ∈ set P. period w p" and "pmin P < ❙|w❙|"
  shows "∀ q ∈ set (reduced P). period (drop (pmin P) w) q" (is "∀ q ∈ set ?Q. period ?w q")
proof (cases "pmin P = 0")
  assume "pmin P = 0"
  hence "pmin ?Q = 0"
    using reduced_triv_iff by auto
  thus ?thesis
    unfolding pmin_zero_iff by fastforce
next
  let ?m = "pmin P"
  assume "?m ≠ 0"
  hence "P ≠ []"
    by auto 
  have "pmin P ∈ set P"
    by (rule pmin_mem, fact)
  hence per1: "period w ?m"
    using ‹?m ≠ 0› pers ‹P ≠ []› by blast
  show "∀q∈set ?Q. period (drop (pmin P) w) q"
  proof
    fix q assume "q ∈ set ?Q"
    show "period ?w q"
    proof (rule reduced_memE[OF ‹P ≠ []› ‹q ∈ set ?Q›])
      assume "q = pmin P"
      show ?thesis
        unfolding ‹q = pmin P ›
        using per1 period_fac_period' by blast
    next
      assume "q + ?m ∈ set P"
      have split_w: "(take ?m w) ⋅ (drop ?m w) = w"
        by simp
      have len: "❙|take ?m w❙| = ?m" and "drop ?m w ≠ ε"
        using assms(2) by simp_all 
      have per2: "period w (?m + q)"
        unfolding add.commute[of _ q] len using pers ‹q + ?m ∈ set P› by force
      show ?thesis
        using periods_drop[of "take ?m w" "drop ?m w" q] per1 per2
        unfolding split_w len.   
    qed
  qed
qed

lemma periods_prepend_periods:
  assumes "∀ q ∈ set (reduced P). period w q" (is "∀ q ∈ set ?Q. period w q") 
  shows "∀ p ∈ set P. period (prepend (pmin P) w) p" (is "∀ p ∈ set P. period ?w p")
proof (cases "pmin P = 0")
  let ?m = "pmin P"
  assume "?m ≠ 0"
  with pos_min_reduced_mem[OF this]
  have per1: "period w ?m"
    using assms(1) by force
  show "∀p ∈ set P. period ?w p"
  proof
    fix p assume "p ∈ set P"
    show "period ?w p"
    proof (cases "p = ?m ∨ p = 0")
      assume a: "¬ (p = ?m ∨ p = 0)"
      hence split_p: "?m + (p - ?m) = p" and "p - ?m ≠ 0"
        using ppos_min ‹p ∈ set P› a  ‹p ∈ set P› a pos_mem_reduced(2) by force+ 
      have "p - ?m ∈ set ?Q"
        unfolding reduced_def using a ‹p ∈ set P› by simp 
      hence per2: "period w (p - ?m)"
        using assms ‹p - ?m ≠ 0› by blast
      show ?thesis
        using periods_prepend[OF per1 per2, unfolded split_p].
    next 
      assume "p = ?m ∨ p = 0" 
      then show "period (prepend ?m w) p"
        using per1 period_prepend zero_period by blast
    qed
  qed
qed (use pmin_zero_iff in fastforce)

section ‹Fine-Wilf length›

function FWlength :: "nat list ⇒ nat" where
  "FWlength P =
   (if pmin P = Gcd (set P) then pmin P-1 
    else pmin P + max (pmin P-1) (FWlength (reduced P)))
"
  by simp_all
termination
  by (relation "measure (λ P. sum_list P)") (simp_all add: reduced_decrease) 

lemma FWlength_pos: assumes  "pmin P ≠ 0" "Gcd (set P) ≠ 1" 
  shows  "FWlength P ≠ 0"
proof (cases "pmin P = Gcd (set P)", use assms in force) 
  assume "pmin P ≠ Gcd (set P)"
  hence fw: "FWlength P = pmin P + max (pmin P - 1) (FWlength (reduced P))"
    using FWlength.simps[of P] by argo 
  thus "FWlength P ≠ 0" 
    using ‹pmin P ≠ 0› unfolding fw by blast
qed

section ‹Fine-Wilf word›

fun SFW :: "nat list ⇒ nat ⇒ nat list"  where 
  " SFW P k =  
  (if pmin P  = 0 then []  
      else
         if k ≤ pmin P  then [0..<k]
         else  prepend (pmin P) (SFW (reduced P) (k-(pmin P))))"

lemma nempI [intro]: "❙|w❙| = k ⟹ k ≠ 0 ⟹ w ≠ ε"
  by blast

lemma SFW_length:
  assumes "pmin P ≠ 0"
  shows "❙|SFW P k❙| = k"
  using assms
proof (induction k arbitrary: P rule: less_induct)
  case (less k)
  show "❙|SFW P k❙| = k"
    by (cases "k ≤ pmin P")
      (use SFW.simps[of P k]  prepend_len reduced_triv_iff[of P] less.prems less.IH in force)+  
qed

lemma SFW_alphabet: assumes "n ∈ set (SFW l k)"
  shows  "n < k"
  using assms
proof (induction k arbitrary: l n rule: less_induct)
  case (less k)
  then show ?case 
  proof (cases "pmin l = 0", use empty_iff set_empty SFW.simps in metis) 
    assume "pmin l ≠ 0"
    fix n assume "n ∈ set (SFW l k)"
    then show "n < k"
    proof (cases "k ≤ pmin l", simp add: ‹pmin l ≠ 0›) 
      assume "¬ k ≤ pmin l"
      hence SFW: "SFW l k =  prepend (pmin l) (SFW (reduced l) (k - pmin l))"
        by (simp add: ‹pmin l ≠ 0›)
      show "n < k"
      proof (cases)
        assume "n ∈ set (SFW (reduced l) (k - pmin l))"
        then show "n < k"
          using less.IH[of "k - pmin l" n "reduced l"] ‹¬ k ≤ pmin l› ‹pmin l ≠ 0› by simp 
      next
        assume case2: "n ∉ set (SFW (reduced l) (k - pmin l))"
        hence "n ∈ set (takelen (pmin l) (SFW (reduced l) (k - pmin l)))"
          using ‹n ∈ set (SFW l k)›  unfolding SFW prepend_def set_append by blast
        from in_set_takeD[OF this[unfolded takelen_def]] 
        have "n ∈ set [❙|SFW (reduced l) (k - pmin l)❙|..<pmin l]"
          using case2 unfolding set_append by fast  
        then show "n < k"
          unfolding set_upt atLeastLessThan_iff  using ‹¬ k ≤ pmin l› by simp
      qed
    qed
  qed
qed

lemma SFW_gap: assumes "k - pmin P ≤ i mod pmin P" "i < k" "pmin P < k"
  defines "w ≡ SFW (reduced P) (k - pmin P)"
  shows  "SFW P k  = w ⋅ [❙|w❙|..<pmin P] ⋅ w"
proof-  
  have "0 < pmin P"
    using assms(1,2) linorder_not_less by force
  have "pmin (reduced P) ≠ 0"
    using ‹0 < pmin P› reduced_triv_iff by auto
  have "❙|w❙| ≤ pmin P"
    unfolding w_def 
    using assms(1) SFW_length[OF ‹pmin (reduced P) ≠ 0›, of  "k - pmin P"] mod_le_divisor[OF ‹0 < pmin P›, of i] by linarith 
  have "SFW P k =  prepend (pmin P) (SFW (reduced P) (k - pmin P))"
    using ‹0 < pmin P› assms(3) by simp
  then show ?thesis
    unfolding prepend_def w_def takelen_short[OF ‹❙|w❙| ≤ pmin P›, unfolded w_def] rassoc.
qed

lemma SFW_new_letters: assumes "k - pmin P ≤ i mod pmin P" "i < k" "pmin P < k"
  defines "w ≡ SFW (reduced P) (k - pmin P)"
  shows "(SFW P k)!i = i" and "i mod (pmin P) = i" and "SFW P k  = w ⋅ [❙|w❙|..<pmin P] ⋅ w"
proof-
  let   ?m = "pmin P"
  have "0 < ?m"
    using assms(1,2) linorder_not_less by force
  have "pmin (reduced P) ≠ 0"
    using ‹0 < ?m› reduced_triv_iff by auto

  have "❙|w❙| ≤ ?m"
    unfolding w_def
    using assms(1) SFW_length[OF ‹pmin (reduced P) ≠ 0›, of  "k - ?m"] mod_le_divisor[OF ‹0 < ?m›, of i] by linarith 

  have "SFW P k =  prepend (pmin P) (SFW (reduced P) (k - pmin P))"
    using ‹0 < pmin P› assms(3) by simp
  then show SFW_gap: "SFW P k  = w ⋅ [❙|w❙|..<pmin P] ⋅ w"
    unfolding prepend_def w_def takelen_short[OF ‹❙|w❙| ≤ pmin P›, unfolded w_def] rassoc.

  have "i < ?m"
  proof-
    have "i < i mod ?m + ?m"
      using assms unfolding  le_diff_conv by force 
    hence "i div ?m = 0"
      unfolding add_less_cancel_left[of "i mod ?m" "i div ?m*?m" ?m, unfolded mod_div_mult_eq[of i ?m]]
      using ‹0 < ?m› by simp 
    then show "i < ?m"
      using ‹0 < ?m› div_eq_0_iff by simp_all
  qed
  then show "i mod ?m = i"
    by simp
  show "(SFW P k)!i = i"
  proof-
    have "❙|w❙| ≤ i"
      unfolding w_def using SFW_length ‹i mod pmin P = i› assms(1) by auto
    have "i < ❙|w ⋅ [❙|w❙|..<pmin P]❙|"
      by (simp add: ‹❙|w❙| ≤ pmin P› ‹i < pmin P›)
    from nth_append_left[of _ "w ⋅ [❙|w❙|..<?m]" w, unfolded rassoc, folded SFW_gap, OF this]
    have "(SFW P k)!i = (w ⋅ [❙|w❙|..<?m])!i".
    hence upt: "(SFW P k)!i =  [❙|w❙|..<?m]!(i - ❙|w❙|)"
      using nth_append_right[OF ‹❙|w❙| ≤ i›] by presburger
    thus ?thesis 
      using ‹i < ?m›  nth_upt[of "❙|w❙|" "i - ❙|w❙|" ?m, folded upt] 
      unfolding add_diff_inverse[unfolded not_less, OF ‹❙|w❙| ≤ i›] by blast
  qed
qed

theorem SFW_all_periods: assumes "p ∈ set P"
  shows "period (SFW P k) p"
proof (cases "p = 0 ∨ k = 0", fastforce) 
  assume "¬ (p = 0 ∨ k = 0)" 
  with assms
  show "period (SFW P k) p"
  proof (induction k arbitrary: P p rule: less_induct)
    case (less k)
    let ?m = "pmin P" and
      ?Q = "reduced P"
    have "p ≠ 0" "k ≠ 0" "?m ≠ 0" 
      using  ‹p ∈ set P› ‹¬ (p = 0 ∨ k = 0)› pmin_zero_iff by auto 
    show ?case
    proof (cases)
      assume "k ≤ pmin P"
      show "period (SFW P k) p"
        using all_long_pers[of "SFW P k" p]
          le_trans[OF  ‹k ≤ pmin P› ppos_min[OF ‹p ≠ 0› ‹p ∈ set P›]]
        unfolding  SFW_length[OF ‹?m ≠ 0›] by blast 
    next
      assume "¬ k ≤ pmin P"
      hence "k - pmin P < k" "k - pmin P ≠ 0"
        using ‹?m ≠ 0› ‹p ≠ 0› by force+
      have reduced_pers: "∀q∈set (reduced P). period (SFW (reduced P) (k - pmin P)) q"
        using ‹k - pmin P ≠ 0› less.IH[OF ‹k - pmin P < k›]  zero_period by metis
      have "prepend (pmin P) (SFW (reduced P) (k - pmin P)) = SFW P k"
        unfolding SFW.simps[of P k] if_not_P[OF ‹?m ≠ 0›] if_not_P[OF ‹¬ k ≤ ?m›]..
      then show ?thesis
        using periods_prepend_periods[OF reduced_pers] ‹p ∈ set P› by metis
    qed
  qed
qed

lemma SFW_prefix: assumes "pmin P ≠ 0" "pmin P < k" 
  shows "SFW (reduced P) (k - pmin P) <p SFW P k"
proof-
  have "SFW P k = prepend (pmin P) (SFW (reduced P) (k - pmin P))"
    using assms by simp
  hence drop: "SFW (reduced P) (k - pmin P) = drop (pmin P) (SFW P k)"
    unfolding prepend_def using takelen_len drop_pref by metis
  have "SFW P k ≠ ε"
    using SFW_length[OF ‹pmin P ≠ 0›, of k] ‹pmin P < k› less_nat_zero_code nempI by metis 
  hence neq: "drop (pmin P) (SFW P k) ≠ SFW P k"
    using ‹pmin P ≠ 0› drop_neq by blast  
  have "period (SFW P k) (pmin P)"
    using SFW_all_periods[OF pmin_mem[OF ‹pmin P ≠ 0›], of k]. 
  then show ?thesis
    unfolding per_shift drop using neq by blast  
qed  

section ‹Main results›
theorem multiperiodicity_lemma: 
  fixes w :: "nat list"
  assumes len: "FWlength P < ❙|w❙|" and
    pers: "∀ p ∈ (set P). period w p" and 
    not_triv: "pmin P ≠ 0" 
  shows "period w (Gcd (set P))"
proof (cases "Gcd (set P) ∈ set P", use pers not_triv in metis) 
  assume "Gcd (set P) ∉ set P"
  then show ?thesis
    using assms
  proof (induction "❙|w❙|" arbitrary: w P rule: less_induct)
    case less
    then show ?case 
    proof-
      let ?Q = "reduced P" and
        ?m = "pmin P" and
        ?d = "Gcd (set P)"
      let ?w = "drop ?m w"

      have "Gcd (set P) ≠ 0"
        using ‹pmin P ≠ 0› unfolding gcd_zero_iff. 
      have "?m ∈ set P"
        using Gcd_empty ‹Gcd (set P) ≠ 0› pmin_mem_emp[of P] by force
      have "?m ≠ ?d"
        using ‹?m ∈ set P› ‹Gcd (set P) ≠ 0› ‹Gcd (set P) ∉ set P› by auto 
      have "?m ≠ 0"
        using ‹Gcd (set P) ≠ 0› pmin_zero_iff by auto
      from FWlength.simps[of P, unfolded if_not_P[OF ‹?m ≠ ?d›]]
      have "?m ≤ FWlength P"
        by linarith
      have "?m + ?m ≤ ❙|w❙|"
        using FWlength.simps[of P, unfolded if_not_P[OF ‹?m ≠ ?d›]] less.prems(2) by linarith
      hence "?m < ❙|w❙|"
        using ‹?m ≠ 0› by force

      have "pmin ?Q ≠ 0"
        using ‹pmin P ≠ 0› reduced_triv_iff by presburger
      have "period ?w (Gcd (set ?Q))"
      proof (cases "Gcd (set ?Q) ∈ set ?Q")  
        assume "Gcd (set ?Q) ∈ set ?Q"
        thus ?thesis  
          using  periods_reduce_periods[OF less.prems(3)  ‹?m < ❙|w❙|›] by blast
      next
        assume "Gcd (set ?Q) ∉ set ?Q"
        show "period ?w (Gcd (set ?Q))"
        proof (rule less.hyps)
          show "❙|?w❙| < ❙|w❙|"
            using ‹FWlength P < ❙|w❙|› ‹?m ≠ 0› by auto
          show "FWlength ?Q < ❙|?w❙|"
            using ‹FWlength P < ❙|w❙|› ‹?m < ❙|w❙|›
            unfolding ‹FWlength P = ?m + max (?m - 1) (FWlength ?Q)› 
              length_drop less_diff_conv by linarith
          show "∀ p ∈ (set ?Q). period ?w p"
            using less.prems(3) periods_reduce_periods[OF less.prems(3) ‹?m < ❙|w❙|›] by fast
        qed fact+
      qed 
      hence "period (drop ?m w) ?d"
        unfolding reduce_list_Gcd.
      have "Gcd (set P) dvd (?m)"
        using Gcd_dvd_nat ‹?m ∈ set P› by blast
      have "?m ≤ ❙|drop ?m w❙|"
        using ‹?m + ?m ≤ ❙|w❙|› len_after_drop by blast

      have "period w ?m"
        using  ‹∀ p ∈ set P. period w p›
          ‹?m ∈ set P› ‹?m ≠ 0› by blast
      hence "take ?m (drop ?m w) ⋅ drop ?m w = w"
        using ‹period w ?m›[unfolded period_def] 
        using ‹?m + ?m ≤ ❙|w❙|› append_take_drop_id[of "?m" w] take_len[of "?m" w]
          add_leD2[of "?m" "?m" "❙|w❙|"] take_after_drop[of "take (?m) w" "?m" w] 
        by presburger
      then show "period w (Gcd (set P))"
        using prepend_periods[OF  ‹?d dvd ?m› ‹?m ≤ ❙|drop ?m w❙|› ‹period (drop ?m w) ?d›]
        by force 
    qed
  qed
qed       

value "FWlength [5,7,8]"  ― ‹ 9 ›
value "SFW [5,7,8] 9"     ― ‹ [0,0,0,0,4,0,0,0,0] › 
value "reduced [5,7,8]"   ― ‹ [5,2,3] ›
value "FWlength [2,3,5]"  ― ‹ 3 ›
value "SFW [2,3,5] 3"     ― ‹ [0,1,0]›

theorem FW_length_correct: 
  assumes "pmin P ≠ Gcd (set P)"
  shows "¬ period (SFW P (FWlength P)) (Gcd (set P))"
  using assms
proof (induction "FWlength P" arbitrary: P rule: less_induct)
  case less
  show ?case
  proof-
    let ?w  = "SFW P (FWlength P)" and
      ?d =  "Gcd (set P)" and
      ?Q = "reduced P" and
      ?m = "pmin P" 
    have "?m ≠ 0"
      using Gcd_remove0[of "set P"] less.prems pmin_zero_iff[of P] by fastforce 
    hence "?m ∈ set P"
      using pmin.simps(1) pmin_mem[of P] by fastforce
    hence "?m ≠ 1"
      using less.prems Gcd_nat_eq_one by force  
    hence "1 < ?m"
      using ‹?m ≠ 0› by simp  
    have "pmin ?Q ≠ 0"
      using ‹pmin P ≠ 0› reduced_triv_iff by auto
    have "?d ≠ 0"
      using ‹?m ≠ 0› ‹?m ∈ set P› unfolding Gcd_0_iff by force

    have "pmin ?Q ≤ ?m"
      by (simp add: ‹pmin P ≠ 0› pos_min_reduced_mem ppos_min)
    have "?d ≤ ?m"
      using  ‹?m ≠ 0› dvd_imp_le[OF Gcd_dvd, OF ‹?m ∈ set P›] by blast  
    have len_step: "FWlength P = ?m + max (?m - 1) (FWlength ?Q)"
      using  FWlength.simps[of P, unfolded if_not_P[OF less.prems]].
    hence len1: "FWlength ?Q < FWlength P" and len2: "¬ FWlength P ≤ ?m" 
      using ‹1 < ?m›  by linarith+
    have fw_step: "?w = prepend ?m (SFW ?Q (FWlength P - ?m))"
      using SFW.simps[of P "FWlength P",
          unfolded if_not_P[OF ‹?m ≠ 0›] if_not_P[OF len2]].
    show "¬ period ?w ?d" 
    proof (cases "?m - 1 ≤ FWlength ?Q", rule notI)
      assume "period ?w ?d"  "?m - 1 ≤ FWlength ?Q"
        ― ‹prepending  the reduced optimal word›
      hence fwlen: "FWlength ?Q = FWlength P - ?m"
        using len_step by linarith      
      have "pmin ?Q ≠ 0"
        using ‹?m ≠ 0›[unfolded reduced_triv_iff[of P]].
      have "FWlength ?Q ≠ 0"
        using ‹?m - 1 ≤ FWlength ?Q› ‹1 < ?m› by linarith
      hence nemp_step:  "SFW ?Q (FWlength ?Q) ≠ ε"
        using SFW_length[OF ‹pmin ?Q ≠ 0›, of "FWlength ?Q"] by (elim nempI)
      have SFW: "?w = prepend ?m (SFW ?Q (FWlength ?Q))" ― ‹the P-optimal word contains the Q-optimal word›
        using fw_step unfolding fwlen.
      have "period (SFW ?Q (FWlength ?Q)) ?d" ― ‹which therefore has also the period d›
        using  period_suf_period[OF ‹period ?w ?d›[unfolded SFW prepend_def rassoc] triv_suf]. 
      hence "pmin ?Q = Gcd (set ?Q)" ― ‹which means that ‹Q› contains its gcd, by induction assumption›
        unfolding reduce_list_Gcd using less.hyps[OF len1, unfolded reduce_list_Gcd] by blast
      hence "FWlength ?Q = ?d - 1" ― ‹which means that its optimal length is ‹d - 1››
        unfolding reduce_list_Gcd unfolding FWlength.simps[of ?Q, unfolded if_P[OF ‹pmin ?Q = Gcd (set ?Q)›]] by argo
      from ‹?m - 1 ≤ FWlength ?Q›[unfolded this]
      have "?d = ?m" ― ‹together with the case assumption we get a contradiction›
        using ‹?d ≤ ?m› ‹1 < ?m› by linarith
      thus False
        using ‹pmin (reduced P) = Gcd (set (reduced P))› less.prems reduce_list_Gcd by fastforce
    next
      assume "¬ pmin P - 1 ≤ FWlength (reduced P)"
        ― ‹discontinuity point; see move from [5,7,8]/9 to [2,3,5]/3, that is, from 010 to 000040000;
         the new word is constructed from a word that is too long for the reduced list;›
      hence "FWlength P - ?m = ?m - 1"
        using  add_diff_cancel_left' len_step max.absorb1
          nat_le_linear by metis
      have len: "❙|SFW ?Q (?m - 1)❙| = ?m - 1"
        using SFW_length[OF ‹pmin ?Q ≠ 0›, of "?m - 1"].
          ― ‹the construction consists in taking the prefix of length ‹m - 1›, and inserting the letter ‹[m-1]››
      have "?m - 1 ≤ ?m"
        by simp
      have fw: "?w = (SFW ?Q (?m - 1)) ⋅ [?m-1] ⋅ (SFW ?Q (?m - 1))" 
        using fw_step[unfolded ‹FWlength P - ?m = ?m - 1›] 
        unfolding prepend_def takelen_short[of "SFW ?Q (?m-1)" ?m, unfolded len, OF diff_le_self]
          interval_sing[OF ‹?m ≠ 0›] rassoc.
      show "¬ period ?w ?d"
      proof-
        have pos1: "?w!(?m-1) = ?m-1" 
          unfolding fw using len using Cons_eq_appendI nth_append_length by metis
        have pos2_less: "?m - 1 - ?d < ❙|SFW ?Q (?m - 1)❙|"
          unfolding len using ‹1 < pmin P› ‹Gcd (set P) ≠ 0› by linarith
        have pos2: "?w!(?m-1-?d) = SFW ?Q (?m - 1)!(?m-1-?d)" 
          unfolding fw using len ‹?d ≠ 0› nth_append_left[OF pos2_less] by fast
        have pos2_less: "?w!(?m-1-?d) < ?m-1" 
          using nth_mem[OF pos2_less]  SFW_alphabet unfolding pos2 by blast 
        have eq: "?m - 1 - ?d + ?d = ?m - 1"
          using ‹Gcd (set P) ≤ pmin P› less.prems by fastforce
        have less: "?m - 1 - ?d + ?d < ❙|?w❙|"
          unfolding eq SFW_length[OF ‹?m ≠ 0›] using len2 by linarith 
        show ?thesis
          using period_indeces[OF _ less, unfolded eq pos1] pos2_less by linarith 
      qed
    qed
  qed
qed

theorem FW_maximal_alphabet:
  fixes P u
  assumes all_pers: "∀ p ∈ set P. period u p" and
    non_triv: "pmin P ≠ 0" and
    indeces: "i <  ❙|u❙|" "j <  ❙|u❙|" and
    eq: "(SFW P ❙|u❙|)!i = (SFW P ❙|u❙|)!j" 
  shows "u!i = u!j"
  using assms
proof(induction "❙|u❙|" arbitrary: u P i j rule: less_induct)
  case less
  consider "❙|u❙| ≤ pmin P" | "pmin P < ❙|u❙|"
    by fastforce
  then show "u ! i = u ! j"
  proof (cases)
    assume "❙|u❙| ≤ pmin P"
    hence "SFW P ❙|u❙| = [0..<❙|u❙|]" 
      by force
    hence "i = j"
      using ‹i < ❙|u❙|› ‹j < ❙|u❙|› ‹SFW P ❙|u❙| ! i = SFW P ❙|u❙| ! j› by simp
    thus " u ! i = u ! j"
      by blast
  next
    assume "pmin P < ❙|u❙|" 
    let ?m = "pmin P" and
      ?Q = "reduced P" and
      ?w = "SFW P ❙|u❙|" 
    let ?u = "drop ?m u" and
      ?w'= "SFW ?Q (❙|u❙|- ?m)"

    have lenu: "❙|?u❙| = ❙|u❙| - ?m"
      using ‹?m < ❙|u❙|› by simp
    have "❙|?u❙| < ❙|u❙|" 
      using ‹?m ≠ 0› ‹?m < ❙|u❙|› by force+
    have "❙|u❙| ≠ 0" 
      using ‹?m < ❙|u❙|› by linarith
    have "?m ∈ set P"
      using pmin_mem[OF ‹?m ≠ 0›].
    have "❙|u❙| - ?m ≠ 0"
      using ‹?m < ❙|u❙|› zero_less_diff' by blast

    have "pmin ?Q ≠ 0" "0 < ?m"
      using ‹?m ≠ 0› reduced_triv_iff by presburger+
    hence "❙|?u❙| = ❙|?w'❙|"
      using SFW_length ‹pmin ?Q ≠ 0› lenu by presburger
    have "?m ∈ set ?Q"
      using ‹?m ≠ 0› pos_min_reduced_mem by blast

    have all_pers: "∀ p ∈ set P. period u p"
      using less.prems(1).
    have all_pers': "∀ q ∈ set ?Q. period ?u q"
      using periods_reduce_periods[OF less.prems(1) ‹pmin P < ❙|u❙|›].  
    have "?w = prepend ?m ?w'"
      using ‹?m < ❙|u❙|› ‹pmin P ≠ 0› by force
    have indexIH: "?u ! i = ?u ! j"  if i': "i < ❙|?u❙|" and j': "j < ❙|?u❙|"
      and eq': "SFW ?Q ❙|?u❙| ! i = SFW ?Q ❙|?u❙| ! j" for i j
      using that  less.hyps[OF ‹❙|?u❙| < ❙|u❙|› all_pers' ‹pmin ?Q ≠ 0›] by blast 

    have "period u ?m"
      by (metis all_pers less.prems(2) pmin_mem)
    have "period ?u ?m"
      using  period_suf_period[OF ‹period u (pmin P)› suffix_drop, of ?m] ‹pmin P < ❙|u❙|› by fastforce
    have "period ?w ?m"
      using SFW_all_periods[OF ‹?m ∈ set P›].   
    have "period ?w' ?m"        
      using SFW_all_periods[OF ‹?m ∈ set ?Q›].   

    show "u ! i = u ! j"
    proof-
      have mod_w: "?w!n = ?w!(n mod ?m)" if "n < ❙|u❙|" for n
        using that period_mod[OF ‹period ?w ?m›, unfolded SFW_length[OF ‹?m ≠ 0›]] by blast
      have mod_w': "?w'!n = ?w'!(n mod ?m)" if "n < ❙|?u❙|" for n
        using that period_mod[OF ‹period ?w' ?m›]
        unfolding ‹❙|?u❙| = ❙|?w'❙|› by blast
      have mod_u:  "u!n = u!(n mod ?m)" if "n < ❙|u❙|" for n
        using that period_mod[OF ‹period u ?m›] by blast
      have mod_u': "?u!n = ?u!(n mod ?m)" if "n < ❙|?u❙|" for n
        using that period_mod[OF ‹period ?u ?m›] by blast

      have "?w' ≤p ?w"
        using SFW_prefix[OF ‹?m ≠ 0› ‹?m < ❙|u❙|›] by blast

      have cross_w: "?w'!(n mod ?m) = ?w!(n mod ?m)" if "n < ❙|?u❙|" for n
      proof (rule pref_index[OF ‹?w' ≤p ?w›, of "n mod ?m"])
        show "n mod pmin P < ❙|SFW (reduced P) (❙|u❙| - pmin P)❙|"
          using le_less_trans[OF mod_less_eq_dividend that[unfolded ‹❙|?u❙| = ❙|?w'❙|›]].
      qed
      have cross_u: "?u!(n mod ?m) = u!(n mod ?m)" if "n < ❙|?u❙|" for n
        using mod_u mod_u' that ‹❙|drop (pmin P) u❙| < ❙|u❙|› ‹❙|u❙| ≠ 0›  order_less_trans 
          pref_index[OF per_drop[OF ‹period u (pmin P)›]]  by metis 

      have new_letters:  "?w!i = i"  "i mod ?m = i" if "❙|?u❙| ≤ i mod ?m" "i < ❙|u❙|" for i
        using that SFW_new_letters ‹pmin P < ❙|u❙|›  lenu that(1,2) unfolding length_drop by blast+ 

      have old_letters:  "?w!i < ❙|?u❙|" if "i mod ?m < ❙|?u❙|" "i < ❙|u❙|" for i
        unfolding mod_w[OF that(2)] cross_w[OF that(1), unfolded mod_mod_trivial, symmetric] length_drop 
        using  SFW_alphabet[OF nth_mem[OF that(1)[unfolded ‹❙|?u❙| = ❙|?w'❙|›]]].

― ‹The main proof›
      show  "u ! i = u ! j"
      proof (rule disjE[OF le_less_linear])
        assume "❙|?u❙| ≤ i mod ?m"
        hence "?w!i = i" "i mod ?m = i"
          using new_letters[OF _ ‹i < ❙|u❙|›]  by blast+
        have "❙|?u❙| ≤ j mod ?m"
          using  ‹?w!i = i› ‹?w!i = ?w!j› old_letters[OF _ ‹j < ❙|u❙|›] ‹❙|?u❙| ≤ i mod ?m›[unfolded ‹i mod ?m = i›] 
          by linarith
        hence "?w!j = j" 
          using new_letters[OF _ ‹j < ❙|u❙|›] by blast
        hence "i = j"
          using ‹?w!i = ?w!j› ‹?w!i = i› by argo 
        thus "u ! i = u ! j"
          by blast
      next
        assume i_less: "i mod ?m < ❙|?u❙|"
        hence "?w!i < ❙|?u❙|" 
          using old_letters[OF _ ‹i < ❙|u❙|›] by blast
        have j_less: "j mod ?m < ❙|?u❙|"
          using  ‹?w!i = ?w!j› new_letters[OF _ ‹j < ❙|u❙|›] ‹?w!i < ❙|?u❙|›
          by linarith
        have "?w!(i mod ?m) = ?w!(j mod ?m)"
          using ‹?w!i = ?w!j› mod_w ‹i < ❙|u❙|› ‹j < ❙|u❙|› by metis
        hence "?w'!(i mod ?m) = ?w'!(j mod ?m)"
          using cross_w[OF i_less] cross_w[OF j_less] unfolding mod_mod_trivial by presburger 
        hence "?u!(i mod ?m) = ?u!(j mod ?m)"
          using indexIH[OF i_less j_less] unfolding lenu by blast
        hence "u!(i mod ?m) = u!(j mod ?m)" 
          using cross_u mod_mod_trivial i_less j_less by metis
        thus "u!i = u!j" 
          using mod_u ‹i < ❙|u❙|› ‹j < ❙|u❙|› by force
      qed
    qed
  qed
qed

end