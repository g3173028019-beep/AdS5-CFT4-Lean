import AdS5CFT4.Localization.MassPairs
/-! # Actual radial gamma moments of the full Gaussian-Weyl ensemble
The squared Vandermonde is homogeneous but may vanish. Expanding it in
labelled permutation monomials proves every radius moment without dividing
by the density on its collision locus. -/
open MeasureTheory Finset Real Filter
noncomputable section
namespace AdS5CFT4.Localization.MassRadius

def R {N} (x : cartan N) := ∑ i,(x i)^2
def mon {N} (a : Fin N→ℕ) (x : cartan N) := ∏ i,(x i)^(a i)
def bump {N} (a : Fin N→ℕ) (i j : Fin N) := a j+if j=i then 2 else 0
def coeff {N} (a : Fin N→ℕ) := (N:ℝ)+∑ i,(a i:ℝ)
def step : ℕ → ℝ → ℝ
  | 0,_ => 1
  | k+1,z => z*step k (z+2)
theorem raised {N} (a : Fin N→ℕ) (i : Fin N) (x : cartan N) : mon (bump a i) x=mon a x*(x i)^2 := by
  have h (j : Fin N) : (x j)^(if j=i then 2 else 0)=(if j=i then (x i)^2 else 1) := by by_cases e : j=i <;> simp [e]
  simp only [mon,bump,pow_add,prod_mul_distrib,h];simp
theorem coeff_bump {N} (a : Fin N→ℕ) (i : Fin N) : coeff (bump a i)=coeff a+2 := by
  unfold coeff bump;push_cast
  simp [Finset.sum_add_distrib,add_assoc]
theorem expr {N} (a : Fin N→ℕ) (k : ℕ) (x : cartan N) :
    (R x)^(k+1)*mon a x=∑ i,(R x)^k*mon (bump a i) x := by
  simp only [raised,←Finset.mul_sum]
  unfold R;ring
theorem imon {N} (a : Fin N→ℕ) (k : ℕ) :
    Integrable (fun x : cartan N ↦(R x)^k*mon a x) (gaussianCartan N) := by
  induction k generalizing a with
  | zero =>
    have H := Integrable.fintype_prod (μ:=fun _ : Fin N ↦stdGaussian) (fun i : Fin N ↦by
      simpa only [zero_mul,Real.exp_zero,mul_one] using integrable_tiltedMoment (a i) 0)
    simpa [mon] using H
  | succ k ih =>
    simpa only [expr] using integrable_finsetSum univ (fun i _ ↦ih (bump a i))

theorem base {N} (a : Fin N→ℕ) : ∫ x,mon a x ∂gaussianCartan N=∏ i,tiltedMoment (a i) 0 := by
  simpa only [mon,tiltedMoment,zero_mul,Real.exp_zero,mul_one] using
    integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦stdGaussian) (fun i : Fin N ↦fun z : ℝ ↦z^(a i))
theorem base_bump {N} (a : Fin N→ℕ) (i : Fin N) :
    ∫ x,mon (bump a i) x ∂gaussianCartan N=((a i:ℝ)+1)*∫ x,mon a x ∂gaussianCartan N := by
  have h (j : Fin N) : tiltedMoment (bump a i j) 0=
      (if j=i then (a i:ℝ)+1 else 1)*tiltedMoment (a j) 0 := by
    by_cases e : j=i
    · subst j;simp [bump,tiltedMoment_recurrence]
    · simp [bump,e]
  simp only [base,h,Finset.prod_mul_distrib];simp

theorem mon_radial {N} (a : Fin N→ℕ) (k : ℕ) :
    ∫ x,(R x)^k*mon a x ∂gaussianCartan N=step k (coeff a)*∫ x,mon a x ∂gaussianCartan N := by
  induction k generalizing a with
  | zero => simp [step]
  | succ k ih =>
    simp_rw [expr]
    rw [integral_finsetSum _ (fun i _ ↦imon (bump a i) k)]
    simp_rw [ih,coeff_bump,base_bump,←Finset.mul_sum,←Finset.sum_mul]
    simp [step,coeff,Finset.sum_add_distrib];ring

def index {N} (p q : Equiv.Perm (Fin N)) (i : Fin N) := (p i).val+(q i).val
theorem index_size {N} (p q : Equiv.Perm (Fin N)) : coeff (index p q)=(N:ℝ)^2 := by
  have H (n : ℕ) : 2*(∑ i : Fin n,(i.val:ℝ))=(n:ℝ)*((n:ℝ)-1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc];simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ];linarith
  unfold index coeff;push_cast
  rw [sum_add_distrib,Equiv.sum_comp p (fun i : Fin N ↦(i.val:ℝ)),Equiv.sum_comp q (fun i : Fin N ↦(i.val:ℝ))]
  linarith only [H N]

theorem expanded {N} (x : cartan N) : weylWeight x=∑ p : Equiv.Perm (Fin N),∑ q,eps p*eps q*mon (index p q) x := by
  simpa [sourceWeight,mixedTerm,mon,index] using sourceWeight_expansion (0 : cartan N) x
theorem radial_integral (N k : ℕ) : ∫ x : cartan N,(R x)^k ∂weylMeasure N=step k ((N:ℝ)^2)*partition N := by
  rw [←MassLinear.measure_one N,integral_weylMeasure,integral_weylMeasure]
  have H (x : cartan N) : weylWeight x*(R x)^k=∑ p : Equiv.Perm (Fin N),∑ q,eps p*eps q*((R x)^k*mon (index p q) x) := by
    rw [expanded];simp_rw [sum_mul]
    apply sum_congr rfl;intro p _
    apply sum_congr rfl;intro q _;ring
  simp_rw [H,mul_one,expanded]
  rw [integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦(imon (index p q) k).const_mul _)),
      integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦(show Integrable (mon (index p q)) (gaussianCartan N) by simpa using imon (index p q) 0).const_mul _)),Finset.mul_sum]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _ ↦(imon (index p q) k).const_mul _),
    integral_finsetSum _ (fun q _ ↦(show Integrable (mon (index p q)) (gaussianCartan N) by simpa using imon (index p q) 0).const_mul _),Finset.mul_sum]
  apply sum_congr rfl;intro q _
  rw [integral_const_mul,mon_radial,index_size,integral_const_mul];ring
#print axioms radial_integral
end AdS5CFT4.Localization.MassRadius
