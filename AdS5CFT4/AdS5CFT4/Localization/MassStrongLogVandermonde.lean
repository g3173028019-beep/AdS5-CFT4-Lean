import AdS5CFT4.Localization.MassStrongLogLimit
/-! Identification of the new log-relative insertion with the
original Weyl density itself, on its genuine regular full-measure
locus. This is not an assumed generalized beta ensemble identity. -/
noncomputable section
open Real Filter Set MeasureTheory Finset
namespace AdS5CFT4.Localization.MassStrongCurvature
variable {N:ℕ}

theorem symmetric_log(x:cartan N)(i j:Fin N):
    log |x i-x j|=log |x j-x i|:=by
  rw [show x i-x j=-(x j-x i) by ring,abs_neg]

theorem ordered_log_split(x:cartan N):
    (∑i:Fin N,∑j:Fin N,log |x i-x j|)=
      2*(∑i:Fin N,∑j∈Finset.Ioi i,log |x j-x i|):=by
  have split(i j:Fin N):log |x i-x j|=
      (if i < j then log |x i-x j| else 0)+(if j < i then log |x i-x j| else 0):=by
    rcases lt_trichotomy i j with E|E|E
    · simp [E,not_lt_of_ge E.le]
    · subst j;simp
    · simp [E,not_lt_of_ge E.le]
  have Q:(∑i:Fin N,∑j:Fin N,log |x i-x j|)=
      ∑i:Fin N,∑j:Fin N,((if i < j then log |x i-x j| else 0)+(if j < i then log |x i-x j| else 0)):=by
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    exact split i j
  rw [Q]
  simp only [sum_add_distrib]
  have B:(∑i:Fin N,∑j:Fin N,if j < i then log |x i-x j| else 0)=
      ∑i:Fin N,∑j:Fin N,if i < j then log |x i-x j| else 0:=by
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [symmetric_log x j i]
  rw [B]
  have A:(∑i:Fin N,∑j:Fin N,if i < j then log |x i-x j| else 0)=
      ∑i:Fin N,∑j∈Finset.Ioi i,log |x j-x i|:=by
    apply sum_congr rfl;intro i _
    rw [←sum_filter]
    have H:univ.filter (fun j:Fin N=>i < j)=Finset.Ioi i:=by ext j;simp
    rw [H]
    apply sum_congr rfl;intro j _
    exact symmetric_log x i j
  rw [A]
  ring

theorem log_weyl{ x:cartan N}(H:Function.Injective x):
    log (weylWeight x)=2*(∑i:Fin N,∑j∈Finset.Ioi i,log |x j-x i|):=by
  rw [weylWeight_differences,log_pow]
  have K(i:Fin N)(j:Fin N)(J:j∈Finset.Ioi i):x j-x i≠0:=
    sub_ne_zero.mpr (fun h=>(ne_of_gt (Finset.mem_Ioi.mp J)) (H h))
  rw [log_prod (fun i _=>prod_ne_zero_iff.mpr (K i))]
  have E(i:Fin N):log (∏j∈Finset.Ioi i,(x j-x i))=∑j∈Finset.Ioi i,log |x j-x i|:=by
    rw [log_prod (K i)]
    simp_rw [log_abs]
  simp_rw [E]
  norm_num

theorem logInsertion_is_weyl{x:cartan N}(H:Function.Injective x):
    logInsertion x=2*log (weylWeight x):=by
  rw [log_weyl H]
  unfold logInsertion
  rw [←mul_sum,Fintype.sum_prod_type,ordered_log_split] <;> ring

theorem logVariance_is_weyl(N:ℕ):
    normVariance N (logInsertion (N:=N))=4*normVariance N (fun x=>log (weylWeight x)):=by
  unfold normVariance
  have E:logInsertion (N:=N) =ᵐ[weylMeasure N] fun x=>2*log (weylWeight x):=
    (regular_weyl N).mono (fun x H=>logInsertion_is_weyl H)
  rw [integral_congr_ae E,integral_const_mul]
  have Y:(fun x:cartan N=>logInsertion x^2) =ᵐ[weylMeasure N]
      (fun x=>4*(log (weylWeight x))^2):=E.mono (fun x H=>by
        change logInsertion x=2*log (weylWeight x) at H
        change logInsertion x^2=4*(log (weylWeight x))^2
        rw [H];ring)
  rw [integral_congr_ae Y,integral_const_mul]
  ring

#print axioms logInsertion_is_weyl
#print axioms logVariance_is_weyl
end AdS5CFT4.Localization.MassStrongCurvature
