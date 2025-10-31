theory Multiperiodic
  imports CoWBasic

begin

section \<open>Positive minimum of a list\<close>

fun pos_min :: "nat \<Rightarrow> nat \<Rightarrow> nat"  where 
  "pos_min a 0 = a"
| "pos_min 0 (Suc a) = Suc a"
| "pos_min (Suc a) (Suc b) = min (Suc a) (Suc b)"

lemma pos_min_zero_iff: "pos_min a b = 0 \<longleftrightarrow> a = 0 \<and> b = 0"
  by (cases b, simp, cases a, simp_all)   

lemma pos_min_or: "pos_min a b = a \<or> pos_min a b = b"
  by (cases b, simp, cases a, simp, simp, force)

fun pmin :: "nat list \<Rightarrow> nat" where
  "pmin [] = 0"
|"pmin (h # t) = pos_min h (pmin t)"

lemma pmin_zero_iff: "pmin P = 0 \<longleftrightarrow> (\<forall> x \<in> set P. x = 0)"
  by (rule, induct P,simp_all add: pos_min_zero_iff) (induct P, auto)

lemma pmin_zero_iff_alt: "pmin P = 0 \<longleftrightarrow> (\<forall> x \<in> set P. x = 0)"
proof 
  show "pmin P = 0 \<Longrightarrow> \<forall>x\<in>set P. x = 0"
  proof (induct P)
    case Nil
    then show ?case 
      by simp
  next
    case (Cons a P)
    then show ?case
      using pos_min_zero_iff by fastforce 
  qed
  show " \<forall>x\<in>set P. x = 0 \<Longrightarrow> pmin P = 0 "   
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

theorem ppos_min: assumes "p \<noteq> 0" "p \<in> (set P)" 
  shows "pmin P \<le> p"
  using assms
proof (induction P, force)
  case (Cons a P)
  show ?case 
  proof (rule disjE[OF set_ConsD[OF \<open>p \<in> set (a#P)\<close>]])
    assume "p = a"
    show "pmin (a # P) \<le> p"
      unfolding pmin.simps \<open>p = a\<close> 
      by (cases "pmin P", simp, cases a, use  \<open>p \<noteq> 0\<close> \<open>p = a\<close> in blast) auto 
  next
    assume "p \<in> set P"
    show "pmin (a # P) \<le> p"
      unfolding pmin.simps
      by (rule pos_min.cases[of "(a,pmin P)"]) 
        (use Cons.IH \<open>p \<noteq> 0\<close> \<open>p \<in> set P\<close> pmin_zero_iff in simp_all)
  qed
qed

lemma pmin_mem: "pmin P \<noteq> 0 \<Longrightarrow> pmin P \<in> set  P"
proof (induction P, force)
  case (Cons a P)
  show ?case 
  proof (cases rule: disjE[OF pos_min_or], force)
    assume c: "pos_min a (pmin P) = pmin P"
    hence "pmin P \<noteq> 0"
      using Cons.prems pmin.simps(2)[of a P] by force
    from Cons.IH[OF this]
    show "pmin (a#P) \<in> set (a # P)"
      using c by simp
  qed
qed

lemma pmin_mem_emp:  "P \<noteq> [] \<Longrightarrow> pmin P \<in> set  P"
  using pmin_mem pmin_zero_iff hd_in_set by metis 

lemma gcd_zero_iff: "Gcd (set P) = 0 \<longleftrightarrow> pmin P = 0"
  unfolding pmin_zero_iff Gcd_0_iff by blast

section \<open>Reduced periods\<close>

definition reduced :: "nat list \<Rightarrow> nat list" where
  "reduced P  \<equiv> map (\<lambda> x. (if x = pmin P then x else x - pmin P)) P"

lemma pos_min_reduced_mem: assumes "pmin P \<noteq> 0" 
  shows "pmin P \<in> set (reduced P)"
proof-
  have "P \<noteq> []"
    using assms pmin.simps(1) by blast
  show ?thesis
    using assms pmin_mem[OF \<open>pmin P \<noteq> 0\<close>] 
    unfolding reduced_def Let_def 
    by simp
qed


lemma reduced_memE: assumes "P \<noteq> []" "k \<in> set(reduced P)"
  obtains "k = pmin P" | "k + pmin P \<in> set P"
proof (cases "k = pmin P \<or> k  = 0", use pmin_mem_emp[OF \<open>P \<noteq> []\<close>] in  force)
  assume a: "\<not> (k = pmin P \<or> k = 0)"
  then obtain n where "n \<in> set P" "k = n - pmin P"
    using assms unfolding reduced_def by auto
  then show thesis
    using a that unfolding \<open>k = n - pmin P\<close> by simp
qed     

lemma assumes "\<exists> x. P x"
  shows Q
  using assms
proof (rule exE)
  fix x
  assume "P x"
  show Q
    sorry
qed
  

lemma pos_mem_reduced:  assumes "x \<in> set P" "x \<noteq> 0" "x \<noteq> pmin P"
  shows "x - pmin P \<in> set (reduced P)" "x -pmin P \<noteq> 0"
  unfolding reduced_def using ppos_min[OF \<open>x \<noteq> 0\<close> \<open>x \<in> set P\<close>] assms by fastforce+ 

lemma Gcd_remove0: "Gcd M = Gcd (M - {0 :: 'a :: semiring_Gcd})" 
proof-
  have "(\<forall> m \<in> M. b dvd m) \<longleftrightarrow> (\<forall> m \<in> (M - {0}). b dvd m)" for b
    by blast+
  thus ?thesis
    unfolding Gcd_Lcm by presburger
qed   

lemma assumes P and "P \<longrightarrow> Q"
  shows "R"
proof-
  have Q
    using \<open>P \<longrightarrow> Q\<close> \<open>P\<close> by (rule mp)
  show R 
    sorry
qed


lemma assumes "P \<longrightarrow> Q" and P
  shows "R"
  using assms
proof (rule impE)
  assume Q
  show R
    sorry
qed

thm exE

theorem pos_monotone_list: assumes all: "\<forall> x \<in> set P. x = 0 \<or> x = n"
  shows "pmin P = Gcd (set P) \<and> (Gcd (set P) = 0 \<or> Gcd (set P) = n)" 
  using assms
proof (induction P)
  case Nil
  then show ?case  by simp
next
  case (Cons a P)
  show ?case 
  proof
    have "\<forall>x\<in>set P. x = 0 \<or> x = n" and a_or: "a = 0 \<or> a = n"
      by (simp_all add: Cons.prems)
    from Cons.IH[OF this(1)] 
    have IH1: "pmin P = Gcd (set P)" and IH2: "Gcd (set P) = 0 \<or> Gcd (set P) = n"
      by blast+
    show "Gcd (set (a # P)) = 0 \<or> Gcd (set (a # P)) = n"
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
            unfolding IH1 \<open>Gcd (set P) = 0\<close> \<open>a = n\<close> by simp
        next 
          assume "Gcd (set P) = n" 
          show ?thesis 
            unfolding IH1 \<open>Gcd (set P) = n\<close> \<open>a = n\<close>
            using pos_min_or by auto
        qed
      qed
    qed
  qed
qed

lemma subtract_list_sum_le:
  assumes "m \<noteq> (0 :: nat)"
  shows "sum_list (map (\<lambda> x. if x = m then x else x - m) P) \<le> sum_list P"
  by (induct P) force+

lemma subtract_list_sum_less:
  assumes "m \<noteq> (0 :: nat)" and notall: "\<not> (\<forall> x \<in> set P. x = 0 \<or> x = m)"
  shows "sum_list (map (\<lambda> x. if x = m then x else x - m) P) < sum_list P"
  using assms
proof(induction P, force)
  case (Cons a P)
  show ?case
  proof (cases "a = 0 \<or> a = m")
    assume "a = 0 \<or> a = m"
    hence prem: "\<not> (\<forall>x\<in>set P. x = 0 \<or> x = m)"
      using Cons.prems(2) by simp
    show ?case
      unfolding sum_list.Cons list.map(2)       
      by (rule add_le_less_mono[OF _ Cons.IH[OF Cons.prems(1) prem]]) (simp add: prem) 
  next
    assume "\<not> (a = 0 \<or> a = m)"
    hence "(if a = m then a else a - m) < a"
      using \<open>m \<noteq> 0\<close> by simp
    thus ?case
      unfolding sum_list.Cons list.map(2)  using Cons.IH[OF Cons.prems(1)] 
      using subtract_list_sum_le[OF \<open>m \<noteq> 0\<close>, of P] by force
  qed
qed

lemma reduced_decrease: assumes not_gcd: "pmin P \<noteq> Gcd (set P)"
  shows "sum_list (reduced P) < sum_list P"
proof-
  have pos: "pmin P \<noteq> 0"
  proof
    assume "pmin P = 0" 
    hence "x = 0" if "x \<in> set P" for x
      by (simp add: pmin_zero_iff that)
    thus False
      using not_gcd pos_monotone_list by auto
  qed
  have monotone: "\<not> (\<forall> x \<in> set P. x = 0 \<or> x = n)" for n
    using not_gcd pos_monotone_list by force
  show "sum_list (reduced P) < sum_list P"
    unfolding reduced_def Let_def
    by (simp add: monotone pos subtract_list_sum_less)
qed

lemma reduced_triv_iff: "pmin P = 0 \<longleftrightarrow> pmin (reduced P) = 0"
proof  
  assume "pmin P = 0" 
  then show  "pmin (reduced P) = 0"
    unfolding pmin_zero_iff reduced_def
    using \<open>pmin P = 0\<close> by force 
next
  assume "pmin (reduced P) = 0"
  then have all_zero: "(if a = pmin P then a else a - pmin P) = 0" if "a \<in> (set P)" for a 
    using that unfolding pmin_zero_iff reduced_def
      Let_def set_map by blast
  show  "pmin P = 0"
    by (cases "P = []", force, use all_zero pmin_mem in metis)
qed          

lemma reduce_list_Gcd: "Gcd (set (reduced P)) = Gcd (set P)"
proof-
  have  "(\<forall>x \<in> set (reduced P). b dvd x) \<longleftrightarrow> (\<forall>x \<in> set P. b dvd x)"  for b
    unfolding Ball_def 
  proof
    assume all: "\<forall>x. x \<in> set (reduced P) \<longrightarrow> b dvd x"
    show "\<forall>x. x \<in> set P \<longrightarrow> b dvd x"
    proof (rule, rule)
      fix x assume "x \<in> set P"
      show "b dvd x"
      proof (cases "x = 0", simp, cases "x = pmin P")
        assume "x \<noteq> 0" "x = pmin P"
        hence "x \<in> set (reduced P) - {0}"
          using \<open>x \<noteq> 0\<close> pos_min_reduced_mem by auto 
        thus "b dvd x"
          using all by blast
      next
        assume "x \<noteq> 0" "x \<noteq> pmin P"
        with ppos_min[OF \<open>x \<noteq> 0\<close> \<open>x \<in> set P\<close>]
        have "x - pmin P \<in> set (reduced P) - {0}"
          using pos_mem_reduced[OF \<open>x \<in> set P\<close> \<open>x \<noteq> 0\<close>] 
          unfolding reduced_def using \<open>x \<in> set P\<close> by blast
        hence "b dvd x - pmin P"
          using all by blast
        have "b dvd pmin P"
          using all pos_min_reduced_mem[of P] gcd_nat.extremum[of b] 
          by (cases "pmin P = 0") simp_all
        thus "b dvd x"
          using \<open>b dvd x - pmin P\<close> \<open>pmin P \<le> x\<close> dvd_diffD by blast  
      qed
    qed
  next
    assume all: "\<forall>x. x \<in> set P \<longrightarrow> b dvd x"
    show "\<forall>x. x \<in> set (reduced P) \<longrightarrow> b dvd x"
    proof (cases "P = []", simp add: reduced_def, rule, rule) 
      fix x assume "P \<noteq> []" and a: "x \<in> set (reduced P)"
      show "b dvd x"
      proof (cases "x = 0", simp, rule reduced_memE[OF \<open>P \<noteq> []\<close> a])
        assume "x \<noteq> 0"  "x = pmin P"
        hence "x \<in> set P"
          using \<open>x \<noteq> 0\<close> pmin.simps(1) pmin_mem by metis  
        thus "b dvd x"
          using all by blast
      next
        assume "x + pmin P \<in> set P"
        hence "b dvd x + pmin P" "P \<noteq> []"
          using all by fastforce+
        have "b dvd pmin P"
          by (cases "pmin P = 0", force) (use all pmin_mem in simp)
        thus "b dvd x"
          using \<open>b dvd x + pmin P\<close>
          by (simp add: dvd_add_left_iff)   
      qed
    qed
  qed
  thus "Gcd (set (reduced P)) = Gcd (set P)"
    unfolding  Gcd_Lcm by presburger
qed

section \<open>Prepend\<close>

definition takelen :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where 
  "takelen n w \<equiv> take n (w \<cdot> [\<^bold>|w\<^bold>|..<n])"

lemma takelen_len[simp]: "\<^bold>|takelen n w\<^bold>| = n"
  by (simp add: takelen_def)

lemma takelen_short: "\<^bold>|w\<^bold>| \<le> n \<Longrightarrow> takelen n w = w \<cdot> [\<^bold>|w\<^bold>|..<n]"
  by (simp add: takelen_def) 

lemma interval_sing:  "n \<noteq> 0 \<Longrightarrow> [n-1..<n] = [n-1]"
  using upt_Suc_append[of "n-1" "n-1"] by simp

lemmas takelen_long[simp] = short_take_append

definition prepend :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "prepend n w = takelen n w \<cdot> w"

lemma prepend_len[simp]: "\<^bold>|prepend n w\<^bold>| = n + \<^bold>|w\<^bold>|"
  unfolding prepend_def by simp

lemma takelen_take_add: "takelen m w \<cdot> take k w = take (m + k) (prepend m w)"
  unfolding take_add prepend_def using refl[of "takelen m w \<cdot> w", unfolded append_eq_conv_conj]  unfolding takelen_len[of m w]  by argo

section \<open>Inductive properties of periods\<close>

lemma per_lemma_step:
  fixes u v w :: "'a list"
  defines "w' \<equiv> u \<cdot> w" and "v' \<equiv> u \<cdot> v"
  shows "w' \<le>p u \<cdot> w' \<and> w' \<le>p v' \<cdot> w' \<longleftrightarrow>  w \<le>p u \<cdot> w \<and> w \<le>p v \<cdot> w"
proof
  assume a1: "w \<le>p u \<cdot> w \<and> w \<le>p v \<cdot> w"
  show "w' \<le>p u \<cdot> w' \<and> w' \<le>p v' \<cdot> w'"
    unfolding w'_def v'_def
  proof
    show "u \<cdot> w \<le>p u \<cdot> u \<cdot> w"
      unfolding pref_cancel_conv using a1 by blast
    show "u \<cdot> w \<le>p (u \<cdot> v) \<cdot> u \<cdot> w"
      unfolding pref_cancel_conv rassoc using a1 pref_prolong[of w v w "u \<cdot> w"] by blast 
  qed 
next
  assume a2: "w' \<le>p u \<cdot> w' \<and> w' \<le>p v' \<cdot> w'"
  hence "w \<le>p u \<cdot> w" "w \<le>p v \<cdot> w'"
    unfolding w'_def v'_def
    by force+
  then show "w \<le>p u \<cdot> w \<and> w \<le>p v \<cdot> w"
    unfolding w'_def
    using pref_prod_pref by blast
qed

lemma periods_drop:
  assumes 
    pers: "period (u \<cdot> w) \<^bold>|u\<^bold>|" "period (u \<cdot> w) (\<^bold>|u\<^bold>| + k)"
  shows "period w k"
  unfolding period_def
proof (rule iffD1[OF per_lemma_step conjI, THEN conjunct2])
  show "u \<cdot> w \<le>p u \<cdot> u \<cdot> w"
    using pers(1)[unfolded period_def] by simp
  show "u \<cdot> w \<le>p (u \<cdot> take k w) \<cdot> u \<cdot> w"
    using pers(2)[unfolded period_def take_add] by auto
qed  

lemma period_prepend:  
  assumes  "period w m" 
  shows "period (prepend m w) m"
  by (rule disjE[OF linear, of m "\<^bold>|w\<^bold>|"]) (use assms prepend_def takelen_def in simp_all)

lemma periods_prepend:  
  assumes  pers: "period w m" "period w k"
  shows "period (prepend m w) (m + k)"
proof-
  have "w \<le>p takelen m w \<cdot>  w"
    using period_prepend[OF pers(1)] unfolding prepend_def by simp
  then show ?thesis
    unfolding period_def takelen_take_add[symmetric] unfolding prepend_def 
    using per_lemma_step[of "takelen m w" w, folded period_def] pers(2)[unfolded period_def]
    by blast
qed

lemma periods_reduce_periods: 
  assumes pers: "\<forall> p \<in> set P. period w p" and "pmin P < \<^bold>|w\<^bold>|"
  shows "\<forall> q \<in> set (reduced P). period (drop (pmin P) w) q" (is "\<forall> q \<in> set ?Q. period ?w q")
proof (cases "pmin P = 0")
  assume "pmin P = 0"
  hence "pmin ?Q = 0"
    using reduced_triv_iff by auto
  thus ?thesis
    unfolding pmin_zero_iff by fastforce
next
  let ?m = "pmin P"
  assume "?m \<noteq> 0"
  hence "P \<noteq> []"
    by auto 
  have "pmin P \<in> set P"
    by (rule pmin_mem, fact)
  hence per1: "period w ?m"
    using \<open>?m \<noteq> 0\<close> pers \<open>P \<noteq> []\<close> by blast
  show "\<forall>q\<in>set ?Q. period (drop (pmin P) w) q"
  proof
    fix q assume "q \<in> set ?Q"
    show "period ?w q"
    proof (rule reduced_memE[OF \<open>P \<noteq> []\<close> \<open>q \<in> set ?Q\<close>])
      assume "q = pmin P"
      show ?thesis
        unfolding \<open>q = pmin P \<close>
        using per1 period_fac_period' by blast
    next
      assume "q + ?m \<in> set P"
      have split_w: "(take ?m w) \<cdot> (drop ?m w) = w"
        by simp
      have len: "\<^bold>|take ?m w\<^bold>| = ?m" and "drop ?m w \<noteq> \<epsilon>"
        using assms(2) by simp_all 
      have per2: "period w (?m + q)"
        unfolding add.commute[of _ q] len using pers \<open>q + ?m \<in> set P\<close> by force
      show ?thesis
        using periods_drop[of "take ?m w" "drop ?m w" q] per1 per2
        unfolding split_w len.   
    qed
  qed
qed

lemma periods_prepend_periods:
  assumes "\<forall> q \<in> set (reduced P). period w q" (is "\<forall> q \<in> set ?Q. period w q") 
  shows "\<forall> p \<in> set P. period (prepend (pmin P) w) p" (is "\<forall> p \<in> set P. period ?w p")
proof (cases "pmin P = 0")
  let ?m = "pmin P"
  assume "?m \<noteq> 0"
  with pos_min_reduced_mem[OF this]
  have per1: "period w ?m"
    using assms(1) by force
  show "\<forall>p \<in> set P. period ?w p"
  proof
    fix p assume "p \<in> set P"
    show "period ?w p"
    proof (cases "p = ?m \<or> p = 0")
      assume a: "\<not> (p = ?m \<or> p = 0)"
      hence split_p: "?m + (p - ?m) = p" and "p - ?m \<noteq> 0"
        using ppos_min \<open>p \<in> set P\<close> a  \<open>p \<in> set P\<close> a pos_mem_reduced(2) by force+ 
      have "p - ?m \<in> set ?Q"
        unfolding reduced_def using a \<open>p \<in> set P\<close> by simp 
      hence per2: "period w (p - ?m)"
        using assms \<open>p - ?m \<noteq> 0\<close> by blast
      show ?thesis
        using periods_prepend[OF per1 per2, unfolded split_p].
    next 
      assume "p = ?m \<or> p = 0" 
      then show "period (prepend ?m w) p"
        using per1 period_prepend zero_period by blast
    qed
  qed
qed (use pmin_zero_iff in fastforce)

section \<open>Fine-Wilf length\<close>

function FWlength :: "nat list \<Rightarrow> nat" where
  "FWlength P =
   (if pmin P = Gcd (set P) then pmin P-1 
    else pmin P + max (pmin P-1) (FWlength (reduced P)))
"
  by simp_all
termination
  by (relation "measure (\<lambda> P. sum_list P)") (simp_all add: reduced_decrease) 

lemma FWlength_pos: assumes  "pmin P \<noteq> 0" "Gcd (set P) \<noteq> 1" 
  shows  "FWlength P \<noteq> 0"
proof (cases "pmin P = Gcd (set P)", use assms in force) 
  assume "pmin P \<noteq> Gcd (set P)"
  hence fw: "FWlength P = pmin P + max (pmin P - 1) (FWlength (reduced P))"
    using FWlength.simps[of P] by argo 
  thus "FWlength P \<noteq> 0" 
    using \<open>pmin P \<noteq> 0\<close> unfolding fw by blast
qed

section \<open>Fine-Wilf word\<close>

fun GFW :: "nat list \<Rightarrow> nat \<Rightarrow> nat list"  where 
  " GFW l k =  
  (if pmin l  = 0 then []  
      else
         if k \<le> pmin l  then [0..<k]
         else  prepend (pmin l) (GFW (reduced l) (k-(pmin l))))"

lemma nempI [intro]: "\<^bold>|w\<^bold>| = k \<Longrightarrow> k \<noteq> 0 \<Longrightarrow> w \<noteq> \<epsilon>"
  by blast

lemma GFW_length:
  assumes "pmin P \<noteq> 0"
  shows "\<^bold>|GFW P k\<^bold>| = k"
  using assms
proof (induction k arbitrary: P rule: less_induct)
  case (less k)
  show "\<^bold>|GFW P k\<^bold>| = k"
    by (cases "k \<le> pmin P")
      (use GFW.simps[of P k]  prepend_len reduced_triv_iff[of P] less.prems less.IH in force)+  
qed

lemma GFW_alphabet: assumes "n \<in> set (GFW l k)"
  shows  "n < k"
  using assms
proof (induction k arbitrary: l n rule: less_induct)
  case (less k)
  then show ?case 
  proof (cases "pmin l = 0", use empty_iff set_empty GFW.simps in metis) 
    assume "pmin l \<noteq> 0"
    fix n assume "n \<in> set (GFW l k)"
    then show "n < k"
    proof (cases "k \<le> pmin l", simp add: \<open>pmin l \<noteq> 0\<close>) 
      assume "\<not> k \<le> pmin l"
      hence gfw: "GFW l k =  prepend (pmin l) (GFW (reduced l) (k - pmin l))"
        by (simp add: \<open>pmin l \<noteq> 0\<close>)
      show "n < k"
      proof (cases)
        assume "n \<in> set (GFW (reduced l) (k - pmin l))"
        then show "n < k"
          using less.IH[of "k - pmin l" n "reduced l"] \<open>\<not> k \<le> pmin l\<close> \<open>pmin l \<noteq> 0\<close> by simp 
      next
        assume case2: "n \<notin> set (GFW (reduced l) (k - pmin l))"
        hence "n \<in> set (takelen (pmin l) (GFW (reduced l) (k - pmin l)))"
          using \<open>n \<in> set (GFW l k)\<close>  unfolding gfw prepend_def set_append by blast
        from in_set_takeD[OF this[unfolded takelen_def]] 
        have "n \<in> set [\<^bold>|GFW (reduced l) (k - pmin l)\<^bold>|..<pmin l]"
          using case2 unfolding set_append by fast  
        then show "n < k"
          unfolding set_upt atLeastLessThan_iff  using \<open>\<not> k \<le> pmin l\<close> by simp
      qed
    qed
  qed
qed

lemma GFW_gap: assumes "k - pmin P \<le> i mod pmin P" "i < k" "pmin P < k"
  defines "w \<equiv> GFW (reduced P) (k - pmin P)"
  shows  "GFW P k  = w \<cdot> [\<^bold>|w\<^bold>|..<pmin P] \<cdot> w"
proof-  
  have "0 < pmin P"
    using assms(1,2) linorder_not_less by force
  have "pmin (reduced P) \<noteq> 0"
    using \<open>0 < pmin P\<close> reduced_triv_iff by auto
  have "\<^bold>|w\<^bold>| \<le> pmin P"
    unfolding w_def 
    using assms(1) GFW_length[OF \<open>pmin (reduced P) \<noteq> 0\<close>, of  "k - pmin P"] mod_le_divisor[OF \<open>0 < pmin P\<close>, of i] by linarith 
  have "GFW P k =  prepend (pmin P) (GFW (reduced P) (k - pmin P))"
    using \<open>0 < pmin P\<close> assms(3) by simp
  then show ?thesis
    unfolding prepend_def w_def takelen_short[OF \<open>\<^bold>|w\<^bold>| \<le> pmin P\<close>, unfolded w_def] rassoc.
qed

lemma GFW_new_letters: assumes "k - pmin P \<le> i mod pmin P" "i < k" "pmin P < k"
  defines "w \<equiv> GFW (reduced P) (k - pmin P)"
  shows "(GFW P k)!i = i" and "i mod (pmin P) = i" and "GFW P k  = w \<cdot> [\<^bold>|w\<^bold>|..<pmin P] \<cdot> w"
proof-
  let   ?m = "pmin P"
  have "0 < ?m"
    using assms(1,2) linorder_not_less by force
  have "pmin (reduced P) \<noteq> 0"
    using \<open>0 < ?m\<close> reduced_triv_iff by auto

  have "\<^bold>|w\<^bold>| \<le> ?m"
    unfolding w_def
    using assms(1) GFW_length[OF \<open>pmin (reduced P) \<noteq> 0\<close>, of  "k - ?m"] mod_le_divisor[OF \<open>0 < ?m\<close>, of i] by linarith 

  have "GFW P k =  prepend (pmin P) (GFW (reduced P) (k - pmin P))"
    using \<open>0 < pmin P\<close> assms(3) by simp
  then show GFW_gap: "GFW P k  = w \<cdot> [\<^bold>|w\<^bold>|..<pmin P] \<cdot> w"
    unfolding prepend_def w_def takelen_short[OF \<open>\<^bold>|w\<^bold>| \<le> pmin P\<close>, unfolded w_def] rassoc.

  have "i < ?m"
  proof-
    have "i < i mod ?m + ?m"
      using assms unfolding  le_diff_conv by force 
    hence "i div ?m = 0"
      unfolding add_less_cancel_left[of "i mod ?m" "i div ?m*?m" ?m, unfolded mod_div_mult_eq[of i ?m]]
      using \<open>0 < ?m\<close> by simp 
    then show "i < ?m"
      using \<open>0 < ?m\<close> div_eq_0_iff by simp_all
  qed
  then show "i mod ?m = i"
    by simp
  show "(GFW P k)!i = i"
  proof-
    have "\<^bold>|w\<^bold>| \<le> i"
      unfolding w_def using GFW_length \<open>i mod pmin P = i\<close> assms(1) by auto
    have "i < \<^bold>|w \<cdot> [\<^bold>|w\<^bold>|..<pmin P]\<^bold>|"
      by (simp add: \<open>\<^bold>|w\<^bold>| \<le> pmin P\<close> \<open>i < pmin P\<close>)
    from nth_append_left[of _ "w \<cdot> [\<^bold>|w\<^bold>|..<?m]" w, unfolded rassoc, folded GFW_gap, OF this]
    have "(GFW P k)!i = (w \<cdot> [\<^bold>|w\<^bold>|..<?m])!i".
    hence upt: "(GFW P k)!i =  [\<^bold>|w\<^bold>|..<?m]!(i - \<^bold>|w\<^bold>|)"
      using nth_append_right[OF \<open>\<^bold>|w\<^bold>| \<le> i\<close>] by presburger
    thus ?thesis 
      using \<open>i < ?m\<close>  nth_upt[of "\<^bold>|w\<^bold>|" "i - \<^bold>|w\<^bold>|" ?m, folded upt] 
      unfolding add_diff_inverse[unfolded not_less, OF \<open>\<^bold>|w\<^bold>| \<le> i\<close>] by blast
  qed
qed

theorem GFW_all_periods: assumes "p \<in> set P"
  shows "period (GFW P k) p"
proof (cases "p = 0 \<or> k = 0", fastforce) 
  assume "\<not> (p = 0 \<or> k = 0)" 
  with assms
  show "period (GFW P k) p"
  proof (induction k arbitrary: P p rule: less_induct)
    case (less k)
    let ?m = "pmin P" and
      ?Q = "reduced P"
    have "p \<noteq> 0" "k \<noteq> 0" "?m \<noteq> 0" 
      using  \<open>p \<in> set P\<close> \<open>\<not> (p = 0 \<or> k = 0)\<close> pmin_zero_iff by auto 
    show ?case
    proof (cases)
      assume "k \<le> pmin P"
      show "period (GFW P k) p"
        using all_long_pers[of "GFW P k" p]
          le_trans[OF  \<open>k \<le> pmin P\<close> ppos_min[OF \<open>p \<noteq> 0\<close> \<open>p \<in> set P\<close>]]
        unfolding  GFW_length[OF \<open>?m \<noteq> 0\<close>] by blast 
    next
      assume "\<not> k \<le> pmin P"
      hence "k - pmin P < k" "k - pmin P \<noteq> 0"
        using \<open>?m \<noteq> 0\<close> \<open>p \<noteq> 0\<close> by force+
      have reduced_pers: "\<forall>q\<in>set (reduced P). period (GFW (reduced P) (k - pmin P)) q"
        using \<open>k - pmin P \<noteq> 0\<close> less.IH[OF \<open>k - pmin P < k\<close>]  zero_period by metis
      have "prepend (pmin P) (GFW (reduced P) (k - pmin P)) = GFW P k"
        unfolding GFW.simps[of P k] if_not_P[OF \<open>?m \<noteq> 0\<close>] if_not_P[OF \<open>\<not> k \<le> ?m\<close>]..
      then show ?thesis
        using periods_prepend_periods[OF reduced_pers] \<open>p \<in> set P\<close> by metis
    qed
  qed
qed

lemma GFW_prefix: assumes "pmin P \<noteq> 0" "pmin P < k" 
  shows "GFW (reduced P) (k - pmin P) <p GFW P k"
proof-
  have "GFW P k = prepend (pmin P) (GFW (reduced P) (k - pmin P))"
    using assms by simp
  hence drop: "GFW (reduced P) (k - pmin P) = drop (pmin P) (GFW P k)"
    unfolding prepend_def using takelen_len drop_pref by metis
  have "GFW P k \<noteq> \<epsilon>"
    using GFW_length[OF \<open>pmin P \<noteq> 0\<close>, of k] \<open>pmin P < k\<close> less_nat_zero_code nempI by metis 
  hence neq: "drop (pmin P) (GFW P k) \<noteq> GFW P k"
    using \<open>pmin P \<noteq> 0\<close> drop_neq by blast  
  have "period (GFW P k) (pmin P)"
    using GFW_all_periods[OF pmin_mem[OF \<open>pmin P \<noteq> 0\<close>], of k]. 
  then show ?thesis
    unfolding per_shift drop using neq by blast  
qed  

section \<open>Main results\<close>
declare [[show_types]]
theorem multiperiodicity_lemma: 
  fixes w :: "nat list"
  assumes len: "FWlength P < \<^bold>|w\<^bold>|" and
    pers: "\<forall> p \<in> (set P). period w p" and 
    not_triv: "pmin P \<noteq> 0" 
  shows "period w (Gcd (set P))"
proof (cases "Gcd (set P) \<in> set P", use pers not_triv in metis) 
  assume "Gcd (set P) \<notin> set P"
  then show ?thesis
    using assms
  proof (induction "\<^bold>|w\<^bold>|" arbitrary: w P rule: less_induct)
    case less
    then show ?case 
    proof-
      let ?Q = "reduced P" and
        ?m = "pmin P" and
        ?d = "Gcd (set P)"
      let ?w = "drop ?m w"

      have "Gcd (set P) \<noteq> 0"
        using \<open>pmin P \<noteq> 0\<close> unfolding gcd_zero_iff. 
      have "?m \<in> set P"
        using Gcd_empty \<open>Gcd (set P) \<noteq> 0\<close> pmin_mem_emp[of P] by force
      have "?m \<noteq> ?d"
        using \<open>?m \<in> set P\<close> \<open>Gcd (set P) \<noteq> 0\<close> \<open>Gcd (set P) \<notin> set P\<close> by auto 
      have "?m \<noteq> 0"
        using \<open>Gcd (set P) \<noteq> 0\<close> pmin_zero_iff by auto
      from FWlength.simps[of P, unfolded if_not_P[OF \<open>?m \<noteq> ?d\<close>]]
      have "?m \<le> FWlength P"
        by linarith
      have "?m + ?m \<le> \<^bold>|w\<^bold>|"
        using FWlength.simps[of P, unfolded if_not_P[OF \<open>?m \<noteq> ?d\<close>]] less.prems(2) by linarith
      hence "?m < \<^bold>|w\<^bold>|"
        using \<open>?m \<noteq> 0\<close> by force

      have "pmin ?Q \<noteq> 0"
        using \<open>pmin P \<noteq> 0\<close> reduced_triv_iff by presburger
      have "period ?w (Gcd (set ?Q))"
      proof (cases "Gcd (set ?Q) \<in> set ?Q")  
        assume "Gcd (set ?Q) \<in> set ?Q"
        thus ?thesis  
          using  periods_reduce_periods[OF less.prems(3)  \<open>?m < \<^bold>|w\<^bold>|\<close>] by blast
      next
        assume "Gcd (set ?Q) \<notin> set ?Q"
        show "period ?w (Gcd (set ?Q))"
        proof (rule less.hyps)
          show "\<^bold>|?w\<^bold>| < \<^bold>|w\<^bold>|"
            using \<open>FWlength P < \<^bold>|w\<^bold>|\<close> \<open>?m \<noteq> 0\<close> by auto
          show "FWlength ?Q < \<^bold>|?w\<^bold>|"
            using \<open>FWlength P < \<^bold>|w\<^bold>|\<close> \<open>?m < \<^bold>|w\<^bold>|\<close>
            unfolding \<open>FWlength P = ?m + max (?m - 1) (FWlength ?Q)\<close> 
              length_drop less_diff_conv by linarith
          show "\<forall> p \<in> (set ?Q). period ?w p"
            using less.prems(3) periods_reduce_periods[OF less.prems(3) \<open>?m < \<^bold>|w\<^bold>|\<close>] by fast
        qed fact+
      qed 
      hence "period (drop ?m w) ?d"
        unfolding reduce_list_Gcd.
      have "Gcd (set P) dvd (?m)"
        using Gcd_dvd_nat \<open>?m \<in> set P\<close> by blast
      have "?m \<le> \<^bold>|drop ?m w\<^bold>|"
        using \<open>?m + ?m \<le> \<^bold>|w\<^bold>|\<close> len_after_drop by blast

      have "period w ?m"
        using  \<open>\<forall> p \<in> set P. period w p\<close>
          \<open>?m \<in> set P\<close> \<open>?m \<noteq> 0\<close> by blast
      hence "take ?m (drop ?m w) \<cdot> drop ?m w = w"
        using \<open>period w ?m\<close>[unfolded period_def] 
        using \<open>?m + ?m \<le> \<^bold>|w\<^bold>|\<close> append_take_drop_id[of "?m" w] take_len[of "?m" w]
          add_leD2[of "?m" "?m" "\<^bold>|w\<^bold>|"] take_after_drop[of "take (?m) w" "?m" w] 
        by presburger
      then show "period w (Gcd (set P))"
        using prepend_periods[OF  \<open>?d dvd ?m\<close> \<open>?m \<le> \<^bold>|drop ?m w\<^bold>|\<close> \<open>period (drop ?m w) ?d\<close>]
        by force 
    qed
  qed
qed       

value "FWlength [5,7,8]"  \<comment> \<open> 9 \<close>
value "GFW [5,7,8] 9"     \<comment> \<open> [0,0,0,0,4,0,0,0,0] \<close> 
value "reduced [5,7,8]"   \<comment> \<open> [5,2,3] \<close>
value "FWlength [2,3,5]"  \<comment> \<open> 3 \<close>
value "GFW [2,3,5] 3"     \<comment> \<open> [0,1,0]\<close>

theorem FW_length_correct: 
  assumes "pmin P \<noteq> Gcd (set P)"
  shows "\<not> period (GFW P (FWlength P)) (Gcd (set P))"
  using assms
proof (induction "FWlength P" arbitrary: P rule: less_induct)
  case less
  show ?case
  proof-
    let ?w  = "GFW P (FWlength P)" and
      ?d =  "Gcd (set P)" and
      ?Q = "reduced P" and
      ?m = "pmin P" 
    have "?m \<noteq> 0"
      using Gcd_remove0[of "set P"] less.prems pmin_zero_iff[of P] by fastforce 
    hence "?m \<in> set P"
      using pmin.simps(1) pmin_mem[of P] by fastforce
    hence "?m \<noteq> 1"
      using less.prems Gcd_nat_eq_one by force  
    hence "1 < ?m"
      using \<open>?m \<noteq> 0\<close> by simp  
    have "pmin ?Q \<noteq> 0"
      using \<open>pmin P \<noteq> 0\<close> reduced_triv_iff by auto
    have "?d \<noteq> 0"
      using \<open>?m \<noteq> 0\<close> \<open>?m \<in> set P\<close> unfolding Gcd_0_iff by force

    have "pmin ?Q \<le> ?m"
      by (simp add: \<open>pmin P \<noteq> 0\<close> pos_min_reduced_mem ppos_min)
    have "?d \<le> ?m"
      using  \<open>?m \<noteq> 0\<close> dvd_imp_le[OF Gcd_dvd, OF \<open>?m \<in> set P\<close>] by blast  
    have len_step: "FWlength P = ?m + max (?m - 1) (FWlength ?Q)"
      using  FWlength.simps[of P, unfolded if_not_P[OF less.prems]].
    hence len1: "FWlength ?Q < FWlength P" and len2: "\<not> FWlength P \<le> ?m" 
      using \<open>1 < ?m\<close>  by linarith+
    have fw_step: "?w = prepend ?m (GFW ?Q (FWlength P - ?m))"
      using GFW.simps[of P "FWlength P",
          unfolded if_not_P[OF \<open>?m \<noteq> 0\<close>] if_not_P[OF len2]].
    show "\<not> period ?w ?d" 
    proof (cases "?m - 1 \<le> FWlength ?Q", rule notI)
      assume "period ?w ?d"  "?m - 1 \<le> FWlength ?Q"
        \<comment> \<open>prepending  the reduced optimal word\<close>
      hence fwlen: "FWlength ?Q = FWlength P - ?m"
        using len_step by linarith      
      have "pmin ?Q \<noteq> 0"
        using \<open>?m \<noteq> 0\<close>[unfolded reduced_triv_iff[of P]].
      have "FWlength ?Q \<noteq> 0"
        using \<open>?m - 1 \<le> FWlength ?Q\<close> \<open>1 < ?m\<close> by linarith
      hence nemp_step:  "GFW ?Q (FWlength ?Q) \<noteq> \<epsilon>"
        using GFW_length[OF \<open>pmin ?Q \<noteq> 0\<close>, of "FWlength ?Q"] by (elim nempI)
      have gfw: "?w = prepend ?m (GFW ?Q (FWlength ?Q))" \<comment> \<open>the P-optimal word contains the Q-optimal word\<close>
        using fw_step unfolding fwlen.
      have "period (GFW ?Q (FWlength ?Q)) ?d" \<comment> \<open>which therefore has also the period d\<close>
        using  period_suf_period[OF \<open>period ?w ?d\<close>[unfolded gfw prepend_def rassoc] triv_suf]. 
      hence "pmin ?Q = Gcd (set ?Q)" \<comment> \<open>which means that \<open>Q\<close> contains its gcd, by induction assumption\<close>
        unfolding reduce_list_Gcd using less.hyps[OF len1, unfolded reduce_list_Gcd] by blast
      hence "FWlength ?Q = ?d - 1" \<comment> \<open>which means that its optimal length is \<open>d - 1\<close>\<close>
        unfolding reduce_list_Gcd unfolding FWlength.simps[of ?Q, unfolded if_P[OF \<open>pmin ?Q = Gcd (set ?Q)\<close>]] by argo
      from \<open>?m - 1 \<le> FWlength ?Q\<close>[unfolded this]
      have "?d = ?m" \<comment> \<open>together with the case assumption we get a contradiction\<close>
        using \<open>?d \<le> ?m\<close> \<open>1 < ?m\<close> by linarith
      thus False
        using \<open>pmin (reduced P) = Gcd (set (reduced P))\<close> less.prems reduce_list_Gcd by fastforce
    next
      assume "\<not> pmin P - 1 \<le> FWlength (reduced P)"
        \<comment> \<open>discontinuity point; see move from [5,7,8]/9 to [2,3,5]/3, that is, from 010 to 000040000;
         the new word is constructed from a word that is too long for the reduced list;\<close>
      hence "FWlength P - ?m = ?m - 1"
        using  add_diff_cancel_left' len_step max.absorb1
          nat_le_linear by metis
      have len: "\<^bold>|GFW ?Q (?m - 1)\<^bold>| = ?m - 1"
        using GFW_length[OF \<open>pmin ?Q \<noteq> 0\<close>, of "?m - 1"].
          \<comment> \<open>the construction consists in taking the prefix of length \<open>m - 1\<close>, and inserting the letter \<open>[m-1]\<close>\<close>
      have "?m - 1 \<le> ?m"
        by simp
      have fw: "?w = (GFW ?Q (?m - 1)) \<cdot> [?m-1] \<cdot> (GFW ?Q (?m - 1))" 
        using fw_step[unfolded \<open>FWlength P - ?m = ?m - 1\<close>] 
        unfolding prepend_def takelen_short[of "GFW ?Q (?m-1)" ?m, unfolded len, OF diff_le_self]
          interval_sing[OF \<open>?m \<noteq> 0\<close>] rassoc.
      show "\<not> period ?w ?d"
      proof-
        have pos1: "?w!(?m-1) = ?m-1" 
          unfolding fw using len using Cons_eq_appendI nth_append_length by metis
        have pos2_less: "?m - 1 - ?d < \<^bold>|GFW ?Q (?m - 1)\<^bold>|"
          unfolding len using \<open>1 < pmin P\<close> \<open>Gcd (set P) \<noteq> 0\<close> by linarith
        have pos2: "?w!(?m-1-?d) = GFW ?Q (?m - 1)!(?m-1-?d)" 
          unfolding fw using len \<open>?d \<noteq> 0\<close> nth_append_left[OF pos2_less] by fast
        have pos2_less: "?w!(?m-1-?d) < ?m-1" 
          using nth_mem[OF pos2_less]  GFW_alphabet unfolding pos2 by blast 
        have eq: "?m - 1 - ?d + ?d = ?m - 1"
          using \<open>Gcd (set P) \<le> pmin P\<close> less.prems by fastforce
        have less: "?m - 1 - ?d + ?d < \<^bold>|?w\<^bold>|"
          unfolding eq GFW_length[OF \<open>?m \<noteq> 0\<close>] using len2 by linarith 
        show ?thesis
          using period_indeces[OF _ less, unfolded eq pos1] pos2_less by linarith 
      qed
    qed
  qed
qed

theorem FW_maximal_alphabet:
  fixes P u
  assumes all_pers: "\<forall> p \<in> set P. period u p" and
    non_triv: "pmin P \<noteq> 0" and
    indeces: "i <  \<^bold>|u\<^bold>|" "j <  \<^bold>|u\<^bold>|" and
    eq: "(GFW P \<^bold>|u\<^bold>|)!i = (GFW P \<^bold>|u\<^bold>|)!j" 
  shows "u!i = u!j"
  using assms
proof(induction "\<^bold>|u\<^bold>|" arbitrary: u P i j rule: less_induct)
  case less
  consider "\<^bold>|u\<^bold>| \<le> pmin P" | "pmin P < \<^bold>|u\<^bold>|"
    by fastforce
  then show "u ! i = u ! j"
  proof (cases)
    assume "\<^bold>|u\<^bold>| \<le> pmin P"
    hence "GFW P \<^bold>|u\<^bold>| = [0..<\<^bold>|u\<^bold>|]" 
      by force
    hence "i = j"
      using \<open>i < \<^bold>|u\<^bold>|\<close> \<open>j < \<^bold>|u\<^bold>|\<close> \<open>GFW P \<^bold>|u\<^bold>| ! i = GFW P \<^bold>|u\<^bold>| ! j\<close> by simp
    thus " u ! i = u ! j"
      by blast
  next
    assume "pmin P < \<^bold>|u\<^bold>|" 
    let ?m = "pmin P" and
      ?Q = "reduced P" and
      ?w = "GFW P \<^bold>|u\<^bold>|" 
    let ?u = "drop ?m u" and
      ?w'= "GFW ?Q (\<^bold>|u\<^bold>|- ?m)"

    have lenu: "\<^bold>|?u\<^bold>| = \<^bold>|u\<^bold>| - ?m"
      using \<open>?m < \<^bold>|u\<^bold>|\<close> by simp
    have "\<^bold>|?u\<^bold>| < \<^bold>|u\<^bold>|" 
      using \<open>?m \<noteq> 0\<close> \<open>?m < \<^bold>|u\<^bold>|\<close> by force+
    have "\<^bold>|u\<^bold>| \<noteq> 0" 
      using \<open>?m < \<^bold>|u\<^bold>|\<close> by linarith
    have "?m \<in> set P"
      using pmin_mem[OF \<open>?m \<noteq> 0\<close>].
    have "\<^bold>|u\<^bold>| - ?m \<noteq> 0"
      using \<open>?m < \<^bold>|u\<^bold>|\<close> zero_less_diff' by blast

    have "pmin ?Q \<noteq> 0" "0 < ?m"
      using \<open>?m \<noteq> 0\<close> reduced_triv_iff by presburger+
    hence "\<^bold>|?u\<^bold>| = \<^bold>|?w'\<^bold>|"
      using GFW_length \<open>pmin ?Q \<noteq> 0\<close> lenu by presburger
    have "?m \<in> set ?Q"
      using \<open>?m \<noteq> 0\<close> pos_min_reduced_mem by blast

    have all_pers: "\<forall> p \<in> set P. period u p"
      using less.prems(1).
    have all_pers': "\<forall> q \<in> set ?Q. period ?u q"
      using periods_reduce_periods[OF less.prems(1) \<open>pmin P < \<^bold>|u\<^bold>|\<close>].  
    have "?w = prepend ?m ?w'"
      using \<open>?m < \<^bold>|u\<^bold>|\<close> \<open>pmin P \<noteq> 0\<close> by force
    have indexIH: "?u ! i = ?u ! j"  if i': "i < \<^bold>|?u\<^bold>|" and j': "j < \<^bold>|?u\<^bold>|"
      and eq': "GFW ?Q \<^bold>|?u\<^bold>| ! i = GFW ?Q \<^bold>|?u\<^bold>| ! j" for i j
      using that  less.hyps[OF \<open>\<^bold>|?u\<^bold>| < \<^bold>|u\<^bold>|\<close> all_pers' \<open>pmin ?Q \<noteq> 0\<close>] by blast 

    have "period u ?m"
      by (metis all_pers less.prems(2) pmin_mem)
    have "period ?u ?m"
      using  period_suf_period[OF \<open>period u (pmin P)\<close> suffix_drop, of ?m] \<open>pmin P < \<^bold>|u\<^bold>|\<close> by fastforce
    have "period ?w ?m"
      using GFW_all_periods[OF \<open>?m \<in> set P\<close>].   
    have "period ?w' ?m"        
      using GFW_all_periods[OF \<open>?m \<in> set ?Q\<close>].   

    show "u ! i = u ! j"
    proof-
      have mod_w: "?w!n = ?w!(n mod ?m)" if "n < \<^bold>|u\<^bold>|" for n
        using that period_mod[OF \<open>period ?w ?m\<close>, unfolded GFW_length[OF \<open>?m \<noteq> 0\<close>]] by blast
      have mod_w': "?w'!n = ?w'!(n mod ?m)" if "n < \<^bold>|?u\<^bold>|" for n
        using that period_mod[OF \<open>period ?w' ?m\<close>]
        unfolding \<open>\<^bold>|?u\<^bold>| = \<^bold>|?w'\<^bold>|\<close> by blast
      have mod_u:  "u!n = u!(n mod ?m)" if "n < \<^bold>|u\<^bold>|" for n
        using that period_mod[OF \<open>period u ?m\<close>] by blast
      have mod_u': "?u!n = ?u!(n mod ?m)" if "n < \<^bold>|?u\<^bold>|" for n
        using that period_mod[OF \<open>period ?u ?m\<close>] by blast

      have "?w' \<le>p ?w"
        using GFW_prefix[OF \<open>?m \<noteq> 0\<close> \<open>?m < \<^bold>|u\<^bold>|\<close>] by blast

      have cross_w: "?w'!(n mod ?m) = ?w!(n mod ?m)" if "n < \<^bold>|?u\<^bold>|" for n
      proof (rule pref_index[OF \<open>?w' \<le>p ?w\<close>, of "n mod ?m"])
        show "n mod pmin P < \<^bold>|GFW (reduced P) (\<^bold>|u\<^bold>| - pmin P)\<^bold>|"
          using le_less_trans[OF mod_less_eq_dividend that[unfolded \<open>\<^bold>|?u\<^bold>| = \<^bold>|?w'\<^bold>|\<close>]].
      qed
      have cross_u: "?u!(n mod ?m) = u!(n mod ?m)" if "n < \<^bold>|?u\<^bold>|" for n
        using mod_u mod_u' that \<open>\<^bold>|drop (pmin P) u\<^bold>| < \<^bold>|u\<^bold>|\<close> \<open>\<^bold>|u\<^bold>| \<noteq> 0\<close>  order_less_trans 
          pref_index[OF per_drop[OF \<open>period u (pmin P)\<close>]]  by metis 

      have new_letters:  "?w!i = i"  "i mod ?m = i" if "\<^bold>|?u\<^bold>| \<le> i mod ?m" "i < \<^bold>|u\<^bold>|" for i
        using that GFW_new_letters \<open>pmin P < \<^bold>|u\<^bold>|\<close>  lenu that(1,2) unfolding length_drop by blast+ 

      have old_letters:  "?w!i < \<^bold>|?u\<^bold>|" if "i mod ?m < \<^bold>|?u\<^bold>|" "i < \<^bold>|u\<^bold>|" for i
        unfolding mod_w[OF that(2)] cross_w[OF that(1), unfolded mod_mod_trivial, symmetric] length_drop 
        using  GFW_alphabet[OF nth_mem[OF that(1)[unfolded \<open>\<^bold>|?u\<^bold>| = \<^bold>|?w'\<^bold>|\<close>]]].

\<comment> \<open>The main proof\<close>
      show  "u ! i = u ! j"
      proof (rule disjE[OF le_less_linear])
        assume "\<^bold>|?u\<^bold>| \<le> i mod ?m"
        hence "?w!i = i" "i mod ?m = i"
          using new_letters[OF _ \<open>i < \<^bold>|u\<^bold>|\<close>]  by blast+
        have "\<^bold>|?u\<^bold>| \<le> j mod ?m"
          using  \<open>?w!i = i\<close> \<open>?w!i = ?w!j\<close> old_letters[OF _ \<open>j < \<^bold>|u\<^bold>|\<close>] \<open>\<^bold>|?u\<^bold>| \<le> i mod ?m\<close>[unfolded \<open>i mod ?m = i\<close>] 
          by linarith
        hence "?w!j = j" 
          using new_letters[OF _ \<open>j < \<^bold>|u\<^bold>|\<close>] by blast
        hence "i = j"
          using \<open>?w!i = ?w!j\<close> \<open>?w!i = i\<close> by argo 
        thus "u ! i = u ! j"
          by blast
      next
        assume i_less: "i mod ?m < \<^bold>|?u\<^bold>|"
        hence "?w!i < \<^bold>|?u\<^bold>|" 
          using old_letters[OF _ \<open>i < \<^bold>|u\<^bold>|\<close>] by blast
        have j_less: "j mod ?m < \<^bold>|?u\<^bold>|"
          using  \<open>?w!i = ?w!j\<close> new_letters[OF _ \<open>j < \<^bold>|u\<^bold>|\<close>] \<open>?w!i < \<^bold>|?u\<^bold>|\<close>
          by linarith
        have "?w!(i mod ?m) = ?w!(j mod ?m)"
          using \<open>?w!i = ?w!j\<close> mod_w \<open>i < \<^bold>|u\<^bold>|\<close> \<open>j < \<^bold>|u\<^bold>|\<close> by metis
        hence "?w'!(i mod ?m) = ?w'!(j mod ?m)"
          using cross_w[OF i_less] cross_w[OF j_less] unfolding mod_mod_trivial by presburger 
        hence "?u!(i mod ?m) = ?u!(j mod ?m)"
          using indexIH[OF i_less j_less] unfolding lenu by blast
        hence "u!(i mod ?m) = u!(j mod ?m)" 
          using cross_u mod_mod_trivial i_less j_less by metis
        thus "u!i = u!j" 
          using mod_u \<open>i < \<^bold>|u\<^bold>|\<close> \<open>j < \<^bold>|u\<^bold>|\<close> by force
      qed
    qed
  qed
qed

end