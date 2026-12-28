import AdS5CFT4.Localization.AnnularTransferOrthogonality
/-! The literal centered two-time Cartan-Slater observable, not just
formal transfer coefficients. A finite particle–hole edge expansion
gives its exact measured rank-N polynomial covariance, with r^(j-i).
The measure in this construction is the original independent correlated
coordinate pairs with the two vacuum Slater factors. -/
open Real MeasureTheory Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open WilsonMultiplicative JointHermite Annular
open scoped BigOperators Matrix

def mean(N p:ℕ):ℝ:=∑i:Fin N,entry N p i i
def centeredWave(N p:ℕ)(x:cartan N):ℝ:=(traceP N p x-mean N p)*vacuum N x
theorem centered_expand(N p:ℕ)(x:cartan N):
    centeredWave N p x=∑i:Fin N,∑j∈range p,entry N p i (N+j)*wave (excite i (N+j)) x:=by
  unfold centeredWave mean
  rw [sub_mul,transfer_trace_expansion]
  ring

def crossMoment(N p q:ℕ)(r c:ℝ):ℝ:=
  (∫z,centeredWave N p (left z)*centeredWave N q (right r c z) ∂measure N)/normalization N r

def rawMean(N p:ℕ)(r c:ℝ):ℝ:=
  (∫z,traceP N p (left z)*vacuum N (left z)*vacuum N (right r c z) ∂measure N)/normalization N r

theorem measured_mean(N p:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    rawMean N p r c=mean N p:=by
  unfold rawMean
  have E(z:Fin N→SphereGaussianPair.P):traceP N p (left z)*vacuum N (left z)*vacuum N (right r c z)=
      mean N p*(wave (sea N) (left z)*wave (sea N) (right r c z))+
      ∑i:Fin N,∑j∈range p,entry N p i (N+j)*(wave (excite i (N+j)) (left z)*wave (sea N) (right r c z)):=by
    rw [transfer_trace_expansion,add_mul]
    unfold mean vacuum
    rw [mul_assoc]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl;intro i _
    rw [sum_mul]
    apply sum_congr rfl;intro j _;ring
  simp_rw [E]
  rw [integral_add ((basis_i (sea N) (sea N) r c).const_mul _) (integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(basis_i (excite i (N+j)) (sea N) r c).const_mul _)))]
  simp_rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(basis_i (excite i (N+j)) (sea N) r c).const_mul _)),
    integral_finsetSum _ (fun j _=>(basis_i (excite _ (N+j)) (sea N) r c).const_mul _),integral_const_mul,add_div,mul_div_assoc,sum_div,mul_div_assoc]
  change mean N p*mixedNorm (sea N) (sea N) r c+
    ∑i:Fin N,∑j∈range p,entry N p i (N+j)*mixedNorm (excite i (N+j)) (sea N) r c=mean N p
  rw [vac_norm N r c HR R,mul_one,add_eq_left]
  apply sum_eq_zero;intro i _
  apply sum_eq_zero;intro j _
  rw [sea_right_zero i (N+j) (by omega) r c HR,mul_zero]

def pairAtom(N p q:ℕ)(r c:ℝ)(i k:Fin N)(j l:ℕ)(z:Fin N→SphereGaussianPair.P):ℝ:=
   (entry N p i (N+j)*entry N q k (N+l))*
      (wave (excite i (N+j)) (left z)*wave (excite k (N+l)) (right r c z))

theorem pairAtom_i(N p q:ℕ)(r c:ℝ)(i k:Fin N)(j l:ℕ):
    Integrable (pairAtom N p q r c i k j l) (measure N):=
  (basis_i (excite i (N+j)) (excite k (N+l)) r c).const_mul _

theorem pair_expand(N p q:ℕ)(r c:ℝ)(z:Fin N→SphereGaussianPair.P):
    centeredWave N p (left z)*centeredWave N q (right r c z)=
      ∑i:Fin N,∑j∈range p,∑k:Fin N,∑l∈range q,pairAtom N p q r c i k j l z:=by
  rw [centered_expand,centered_expand,sum_mul]
  apply sum_congr rfl;intro i _
  rw [sum_mul]
  apply sum_congr rfl;intro j _
  rw [mul_sum]
  apply sum_congr rfl;intro k _
  rw [mul_sum]
  apply sum_congr rfl;intro l _
  unfold pairAtom;ring

theorem cross_integrable(N p q:ℕ)(r c:ℝ):
    Integrable (fun z=>centeredWave N p (left z)*centeredWave N q (right r c z)) (measure N):=by
  simp_rw [pair_expand]
  exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>
    integrable_finsetSum _ (fun l _=>pairAtom_i N p q r c i k j l))))

theorem integrated_atoms(N p q:ℕ)(r c:ℝ):
    crossMoment N p q r c=
      ∑i:Fin N,∑j∈range p,∑k:Fin N,∑l∈range q,
        (entry N p i (N+j)*entry N q k (N+l))*mixedNorm (excite i (N+j)) (excite k (N+l)) r c:=by
  unfold crossMoment
  simp_rw [pair_expand]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>
    integrable_finsetSum _ (fun l _=>pairAtom_i N p q r c i k j l))))]
  simp_rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>
      integrable_finsetSum _ (fun l _=>pairAtom_i N p q r c _ k j l))),
    integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>pairAtom_i N p q r c _ k _ l)),
    integral_finsetSum _ (fun l _=>pairAtom_i N p q r c _ _ _ l),pairAtom,integral_const_mul,sum_div,mul_div_assoc]
  rfl

theorem exact_weighted_crossing(N p q:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    crossMoment N p q r c=
      ∑i:Fin N,∑j∈range p,entry N p i (N+j)*entry N q i (N+j)*r^(N+j-i.val):=by
  rw [integrated_atoms]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [sum_eq_single i]
  · by_cases H:j<q
    · rw [sum_eq_single j]
      · rw [excite_norm i _ (by omega) r c HR R]
      · intro l _ L
        rw [excite_distinct i i _ _ (by omega) (by omega) r c HR (Or.inr (by omega)),mul_zero]
      · intro J;exact (J (mem_range.mpr H)).elim
    · have E:entry N q i (N+j)=0:=entry_band _ _ _ _ (Or.inl (by have:=i.isLt;omega))
      rw [E,mul_zero,zero_mul]
      apply sum_eq_zero;intro l L
      rw [excite_distinct i i _ _ (by omega) (by omega) r c HR (Or.inr (by have:=mem_range.mp L;omega)),mul_zero]
  · intro k _ K
    apply sum_eq_zero;intro l _
    rw [excite_distinct i k _ _ (by omega) (by omega) r c HR (Or.inl K.symm),mul_zero]
  · intro K;exact (K (mem_univ i)).elim

#print axioms measured_mean
#print axioms exact_weighted_crossing
end AdS5CFT4.Localization.AnnularTransfer
