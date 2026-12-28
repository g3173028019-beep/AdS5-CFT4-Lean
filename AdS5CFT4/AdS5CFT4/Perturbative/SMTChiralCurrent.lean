import AdS5CFT4.Perturbative.SMTBPSSelection

/-! The actual nonnegative-momentum Fourier field of the SMT
bosonic scalar. Its finite-circle color charge contains the
commutator [Φ†_n,Φ_{n+l}] with no assumed selection of equal
momentum difference. We measure its coefficient using the
previously checked real angular Laurent integral. This is the
effective chiral circle, not an identification with a physical
extra target dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset Complex MeasureTheory
open AdS5CFT4.Perturbative.Narain
open scoped ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def circleWave(n:ℤ)(θ:ℝ):ℂ:=cexp (I*(n:ℂ)*(θ:ℂ))

theorem wave_add(a b:ℤ)(θ:ℝ):circleWave a θ*circleWave b θ=circleWave (a+b) θ:=by
  unfold circleWave
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_conj(n:ℤ)(θ:ℝ):conj (circleWave n θ)=circleWave (-n) θ:=by
  unfold circleWave
  rw [←Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

def chiralField {K:ℕ}(Φ:Fin (K+1)→Matrix ι ι ℂ)(θ:ℝ):Matrix ι ι ℂ:=
  ∑s:Fin (K+1),circleWave s.val θ • Φ s

def chiralDensity {K:ℕ}(Φ:Fin (K+1)→Matrix ι ι ℂ)(θ:ℝ):Matrix ι ι ℂ:=
  (chiralField Φ θ)ᴴ*chiralField Φ θ-chiralField Φ θ*(chiralField Φ θ)ᴴ

theorem actual_density {K:ℕ}(Φ:Fin (K+1)→Matrix ι ι ℂ)(θ:ℝ):
    chiralDensity Φ θ=
      ∑r:Fin (K+1),∑s:Fin (K+1),
        circleWave ((s.val:ℤ)-(r.val:ℤ)) θ • ((Φ r)ᴴ*Φ s-Φ s*(Φ r)ᴴ):=by
  unfold chiralDensity chiralField
  simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,wave_conj]
  simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s r=>
    (circleWave s.val θ*circleWave (- (r.val:ℤ)) θ) • (Φ s*(Φ r)ᴴ))]
  simp only [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (circleWave s.val θ),←smul_sub,wave_add]
  congr 2;omega

theorem actual_wave_projection(a l:ℤ):
    (∫θ in (0:ℝ)..2*Real.pi,circleWave (-l) θ*circleWave a θ)/(2*Real.pi)=
      if a=l then 1 else 0:=by
  simp_rw [wave_add]
  change angleResidue (-l+a)=_
  rw [measured_residue]
  have E:-l+a=0↔a=l:=by omega
  simp [E]

def extractedDensity {K:ℕ}(Φ:Fin (K+1)→Matrix ι ι ℂ)(l:ℕ)(i j:ι):ℂ:=
  (∫θ in (0:ℝ)..2*Real.pi,circleWave (-(l:ℤ)) θ*chiralDensity Φ θ i j)/(2*Real.pi)

theorem actual_chiral_charge {K:ℕ}(Φ:Fin (K+1)→Matrix ι ι ℂ)(l:ℕ)(i j:ι):
    extractedDensity Φ l i j=∑r:Fin (K+1),∑s:Fin (K+1),
      if s.val=r.val+l then ((Φ r)ᴴ*Φ s-Φ s*(Φ r)ᴴ) i j else 0:=by
  have W(n:ℤ):Continuous (circleWave n):=by unfold circleWave;fun_prop
  unfold extractedDensity
  simp only [actual_density,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  have H(r s:Fin (K+1)):IntervalIntegrable (fun θ=>
      circleWave (- (l:ℤ)) θ*(circleWave ((s.val:ℤ)-(r.val:ℤ)) θ*
        ((Φ r)ᴴ*Φ s-Φ s*(Φ r)ᴴ) i j)) volume 0 (2*Real.pi):=
    ((W _).mul ((W _).mul continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun s _=>H _ s),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    simp only [←mul_assoc,intervalIntegral.integral_mul_const]
    rw [mul_comm, mul_div_assoc,actual_wave_projection]
    have E:(s.val:ℤ)-(r.val:ℤ)=(l:ℤ)↔s.val=r.val+l:=by omega
    simp [E]
  · intro r _
    convert (IntervalIntegrable.sum Finset.univ (fun s _=>H r s)) using 1
    funext θ
    simp [Finset.sum_apply]

#print axioms actual_density
#print axioms actual_chiral_charge
end AdS5CFT4.Perturbative.SMT
