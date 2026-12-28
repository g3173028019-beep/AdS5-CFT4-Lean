import AdS5CFT4.Perturbative.CircularStringGeometry

/-! # Actual winding-pulsating string in R × S² ⊂ AdS₅ × S⁵
The polar angle is a genuine signed worldsheet coordinate θ(τ), not a
spherical oscillation frequency ansatz. At sinθ=0 the whole string collapses,
but its Cartesian coordinate functions are regular. σ has period 2π and m is
integer winding. Classical conformal-gauge bosonic sigma model input only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PulseCartesianCandidate
open Real Penrose CircularString
set_option linter.unusedSimpArgs false

def chart (q p : ℝ) : Four := ![sin q*cos p,sin q*sin p,cos q,0]
def polar (q p : ℝ) : Four := ![cos q*cos p,cos q*sin p,-sin q,0]
def azimuth (q p : ℝ) : Four := ![-sin q*sin p,sin q*cos p,0,0]
def azimuth2 (q p : ℝ) : Four := ![-sin q*cos p,-sin q*sin p,0,0]

theorem frame (q p : ℝ) :
    d4 (chart q p) (chart q p)=1 ∧ d4 (polar q p) (polar q p)=1 ∧
    d4 (azimuth q p) (azimuth q p)=sin q^2 ∧
    d4 (polar q p) (azimuth q p)=0 := by
  simp only [d4,Fin.sum_univ_four,chart,polar,azimuth,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,mul_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination sin q^2*(Real.sin_sq_add_cos_sq p)+Real.sin_sq_add_cos_sq q
  · linear_combination cos q^2*(Real.sin_sq_add_cos_sq p)+Real.sin_sq_add_cos_sq q
  · linear_combination sin q^2*(Real.sin_sq_add_cos_sq p)
  · ring

theorem true_sphere (q p : ℝ) :
    inner ℝ (sixEucl 0 0 (chart q p)) (sixEucl 0 0 (chart q p))=1 := by
  rw [sixEucl_pair];simp [(frame q p).1]

theorem theta_jet {θ : ℝ→ℝ} {t v : ℝ} (h : HasDerivAt θ v t) (p : ℝ) (j : Fin 4) :
    HasDerivAt (fun s=>chart (θ s) p j) (v*polar (θ t) p j) t := by
  fin_cases j
  · simpa [chart,polar,mul_assoc,mul_comm v] using h.sin.const_mul (cos p)
  · simpa [chart,polar,mul_assoc,mul_comm v] using h.sin.const_mul (sin p)
  · convert h.cos using 1 <;> simp [chart,polar] <;> ring
  · simp [chart,polar]

theorem polar_jet {θ : ℝ→ℝ} {t v : ℝ} (h : HasDerivAt θ v t) (p : ℝ) (j : Fin 4) :
    HasDerivAt (fun s=>polar (θ s) p j) (-v*chart (θ t) p j) t := by
  fin_cases j
  · convert h.cos.const_mul (cos p) using 1 <;> simp [chart,polar] <;> ring
  · convert h.cos.const_mul (sin p) using 1 <;> simp [chart,polar] <;> ring
  · convert h.sin.neg using 1 <;> simp [chart,polar] <;> ring
  · simp [chart,polar]

theorem sigma_jet (q m s : ℝ) (j : Fin 4) :
    HasDerivAt (fun x=>chart q (m*x) j) (m*azimuth q (m*s) j) s := by
  have h:= (hasDerivAt_id s).const_mul m
  have h' : HasDerivAt (fun x=>m*x) m s:=by simpa [mul_comm] using h
  fin_cases j
  · convert h'.cos.const_mul (sin q) using 1 <;> simp [chart,azimuth] <;> ring
  · convert h'.sin.const_mul (sin q) using 1 <;> simp [chart,azimuth] <;> ring
  · simp [chart,azimuth]
  · simp [chart,azimuth]

theorem azimuth_jet (q m s : ℝ) (j : Fin 4) :
    HasDerivAt (fun x=>azimuth q (m*x) j) (m*azimuth2 q (m*s) j) s := by
  have h' : HasDerivAt (fun x=>m*x) m s:=by simpa [mul_comm] using (hasDerivAt_id s).const_mul m
  fin_cases j
  · convert h'.sin.const_mul (-sin q) using 1 <;> simp [azimuth,azimuth2] <;> ring
  · convert h'.cos.const_mul (sin q) using 1 <;> simp [azimuth,azimuth2] <;> ring
  · simp [azimuth,azimuth2]
  · simp [azimuth,azimuth2]

theorem closed (q s : ℝ) (m : ℤ) : chart q ((m:ℝ)*(s+2*π))=chart q ((m:ℝ)*s) := by
  funext j; fin_cases j <;> simp [chart,mul_add,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem spatial_acc (q p : ℝ) (j : Fin 4) :
    azimuth2 q p j = -(sin q^2)*chart q p j-sin q*cos q*polar q p j := by
  fin_cases j <;> simp [azimuth2,chart,polar]
  · linear_combination sin q*cos p*(Real.sin_sq_add_cos_sq q)
  · linear_combination sin q*sin p*(Real.sin_sq_add_cos_sq q)
  · ring

def X (θ : ℝ→ℝ) (m t s : ℝ) : Four := chart (θ t) (m*s)

theorem normal_equation {θ v : ℝ→ℝ} (jet : ∀t,HasDerivAt θ (v t) t)
    (m t s : ℝ) (accel : HasDerivAt v (-m^2*sin (θ t)*cos (θ t)) t) (j : Fin 4) :
    deriv (fun x=>deriv (fun z=>X θ m z s j) x) t-
      deriv (fun x=>deriv (fun z=>X θ m t z j) x) s =
      -(v t^2-m^2*sin (θ t)^2)*X θ m t s j := by
  simp_rw [X,fun t=>(theta_jet (jet t) (m*s) j).deriv,fun s=>(sigma_jet (θ t) m s j).deriv]
  rw [(accel.mul (polar_jet (jet t) (m*s) j)).deriv,((azimuth_jet (θ t) m s j).const_mul m).deriv]
  rw [spatial_acc];ring

-- The actual AdS centre's induced time norm is already independently established.
def V (q p m v a b : ℝ) : Four := a*v • polar q p + b*m • azimuth q p

theorem pullback (κ q p m v : ℝ) :
    amb (centerV κ 0 1) (centerV κ 0 1)+
      d4 (V q p m v 1 0) (V q p m v 1 0)=v^2-κ^2 ∧
    d4 (V q p m v 0 1) (V q p m v 0 1)=m^2*sin q^2 ∧
    d4 (V q p m v 1 0) (V q p m v 0 1)=0 := by
  simp [V,d4,Fin.sum_univ_four,center_induced,polar,azimuth]
  refine ⟨?_,?_,?_⟩
  · calc
      _=v^2*cos q^2+v^2*sin q^2-κ^2 := by linear_combination v^2*cos q^2*(Real.sin_sq_add_cos_sq p)
      _=_ := by linear_combination v^2*(Real.sin_sq_add_cos_sq q)
  · linear_combination m^2*sin q^2*(Real.sin_sq_add_cos_sq p)
  · ring

def lag (T κ q m v : ℝ) := T/2*(-κ^2+v^2-m^2*sin q^2)

theorem momenta_and_force (T κ q m v : ℝ) :
    HasDerivAt (fun p=>lag T p q m v) (-T*κ) κ ∧
    HasDerivAt (fun p=>lag T κ q m p) (T*v) v ∧
    HasDerivAt (fun p=>lag T κ p m v) (-T*m^2*sin q*cos q) q := by
  refine ⟨?_,?_,?_⟩
  · convert ((((hasDerivAt_id κ).pow 2).neg.add_const (v^2-m^2*sin q^2)).const_mul (T/2)) using 1 <;> simp [lag] <;> ring
  · convert ((((hasDerivAt_id v).pow 2).add_const (-κ^2-m^2*sin q^2)).const_mul (T/2)) using 1 <;> simp [lag] <;> ring
  · convert ((((hasDerivAt_sin q).pow 2).const_mul (-m^2)).add_const (-κ^2+v^2)).const_mul (T/2) using 1 <;> simp [lag] <;> ring

end AdS5CFT4.Perturbative.PulseCartesianCandidate
#print axioms AdS5CFT4.Perturbative.PulseCartesianCandidate.normal_equation
#print axioms AdS5CFT4.Perturbative.PulseCartesianCandidate.pullback
#print axioms AdS5CFT4.Perturbative.PulseCartesianCandidate.momenta_and_force
