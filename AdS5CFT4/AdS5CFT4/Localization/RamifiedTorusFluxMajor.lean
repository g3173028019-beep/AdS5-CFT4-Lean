import AdS5CFT4.Localization.RamifiedTorusFluxJets
/-! A single genuine locally uniform summable Gaussian bound for the
normal and tangent flux insertions and both parameter derivatives. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.RamifiedTorus
def fluxSq (p : Pair) : ℝ := (p.1:ℝ)^2+(p.2:ℝ)^2
def gaussRate (d y : ℝ) : ℝ := min (π*y*d/2) (π*y*d⁻¹)
def coeffBound (d x y R : ℝ) : ℝ :=
  (1+d+2*π*(1+y*d+|x|))*(1+R)
def localMajor (d x y R : ℝ) (p : Pair) : ℝ :=
  coeffBound d x y R*Real.exp (π*y*d*R^2)*(1+2/gaussRate d y)*
    Real.exp (-(gaussRate d y/2)*fluxSq p)
theorem rate_pos {d y : ℝ} (hd : 0<d) (hy : 0<y) : 0<gaussRate d y := by
  unfold gaussRate;positivity
theorem shifted_norm_bound {d y R : ℝ} (hd : 0<d) (hy : 0<y) {a : ℝ} (hR : |a|≤R)
    (x e : ℝ) (p : Pair) :
    ‖weight d x y a e p.1 p.2‖≤Real.exp (π*y*d*R^2)*Real.exp (-gaussRate d y*fluxSq p) := by
  rw [actual_weight_norm,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  let m:ℝ:=p.1
  let n:ℝ:=p.2
  have H : m^2/2-R^2≤(m-a)^2 := by
    have Q := pow_le_pow_left₀ (abs_nonneg a) hR 2
    rw [sq_abs] at Q
    nlinarith only [Q,sq_nonneg (m-2*a)]
  have J := mul_le_mul_of_nonneg_left H (show 0≤π*y*d by positivity)
  have U := mul_le_mul_of_nonneg_right (min_le_left (π*y*d/2) (π*y*d⁻¹)) (sq_nonneg m)
  have V := mul_le_mul_of_nonneg_right (min_le_right (π*y*d/2) (π*y*d⁻¹)) (sq_nonneg n)
  change -π*y*(d*(m-a)^2+d⁻¹*n^2)≤π*y*d*R^2+(-gaussRate d y)*fluxSq p
  unfold gaussRate fluxSq
  change -π*y*(d*(m-a)^2+d⁻¹*n^2)≤π*y*d*R^2+(-min (π*y*d/2) (π*y*d⁻¹))*(m^2+n^2)
  nlinarith only [J,U,V]
theorem flux_abs_bounds (p : Pair) :
    |(p.1:ℝ)|≤1+fluxSq p ∧ |(p.2:ℝ)|≤1+fluxSq p := by
  unfold fluxSq
  constructor
  · nlinarith only [sq_nonneg (|(p.1:ℝ)|-1/2),sq_abs (p.1:ℝ),sq_nonneg (p.2:ℝ)]
  · nlinarith only [sq_nonneg (|(p.2:ℝ)|-1/2),sq_abs (p.2:ℝ),sq_nonneg (p.1:ℝ)]
theorem common_coeff_bounds {d y R : ℝ} (hd : 0<d) (hy : 0<y) {a : ℝ} (hR : |a|≤R)
    (x : ℝ) (p : Pair) :
    ‖alphaCoeff d x y a p‖≤coeffBound d x y R*(1+fluxSq p) ∧
    ‖etaCoeff p‖≤coeffBound d x y R*(1+fluxSq p) ∧
    ‖((d*((p.1:ℝ)-a):ℝ):ℂ)‖≤coeffBound d x y R*(1+fluxSq p) ∧
    ‖(p.2:ℂ)‖≤coeffBound d x y R*(1+fluxSq p) := by
  obtain ⟨U,V⟩:=flux_abs_bounds p
  let s:=1+fluxSq p
  have S : 1≤s := by unfold s fluxSq;linarith [sq_nonneg (p.1:ℝ),sq_nonneg (p.2:ℝ)]
  have R0 : 0≤R := (abs_nonneg a).trans hR
  have Q : |(p.1:ℝ)-a|≤(1+R)*s := calc
    _≤|(p.1:ℝ)|+|a|:=abs_sub _ _
    _≤s+R:=add_le_add U hR
    _≤_:=by nlinarith only [mul_nonneg R0 (sub_nonneg.mpr S)]
  have B : |(p.2:ℝ)|≤(1+R)*s := V.trans (by nlinarith only [mul_nonneg R0 (show 0≤s from zero_le_one.trans S)])
  have T : 0≤(1+R)*s := by positivity
  have F : 0≤y*d := by positivity
  have Y : 0≤2*π := by positivity
  have D : 0≤d := hd.le
  refine ⟨?_,?_,?_,?_⟩
  · calc _≤‖((2*π*y*d*((p.1:ℝ)-a):ℝ):ℂ)‖+‖2*π*Complex.I*(x:ℂ)*(p.2:ℂ)‖ := norm_sub_le _ _
      _=2*π*(y*d* |(p.1:ℝ)-a|+|x| * |(p.2:ℝ)|) := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*π*y*d)]
        simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,mul_one,
          Complex.norm_ofNat,abs_of_pos pi_pos];ring
      _≤2*π*(y*d*((1+R)*s)+|x| *((1+R)*s)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left Q F) (mul_le_mul_of_nonneg_left B (abs_nonneg x))) Y
      _≤_:=by
        unfold coeffBound
        change _≤(1+d+2*π*(1+y*d+|x|))*(1+R)*s
        nlinarith only [mul_nonneg (show 0≤1+d+2*π by positivity) T]
  · unfold etaCoeff
    simp only [norm_mul,Complex.norm_I,Complex.norm_intCast,norm_neg,Complex.norm_ofNat,mul_one]
    rw [Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
    calc _≤2*π*((1+R)*s):=mul_le_mul_of_nonneg_left B Y
      _≤_:=by
        unfold coeffBound
        change _≤(1+d+2*π*(1+y*d+|x|))*(1+R)*s
        nlinarith only [mul_nonneg (show 0≤1+d+2*π*(y*d+|x|) by positivity) T]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg D]
    calc _≤d*((1+R)*s):=mul_le_mul_of_nonneg_left Q D
      _≤_:=by unfold coeffBound;change _≤(1+d+2*π*(1+y*d+|x|))*(1+R)*s
              nlinarith only [mul_nonneg (show 0≤1+2*π*(1+y*d+|x|) by positivity) T]
  · rw [Complex.norm_intCast]
    calc _≤(1+R)*s:=B
      _≤_:=by unfold coeffBound;change _≤(1+d+2*π*(1+y*d+|x|))*(1+R)*s
              nlinarith only [mul_nonneg (show 0≤d+2*π*(1+y*d+|x|) by positivity) T]
theorem local_major_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x R : ℝ) :
    Summable (localMajor d x y R) := by
  have A := SphereU1HeatSpectrum.gauss_sum (show 0<gaussRate d y/2 by positivity [rate_pos hd hy])
  have S := A.mul_of_nonneg A (fun _ ↦Real.exp_nonneg _) (fun _ ↦Real.exp_nonneg _)
  apply (S.mul_left (coeffBound d x y R*Real.exp (π*y*d*R^2)*(1+2/gaussRate d y))).congr
  intro p
  unfold localMajor fluxSq
  rw [←Real.exp_add]
  congr 1;congr 1;ring
theorem major_for_insert {d y R : ℝ} (hd : 0<d) (hy : 0<y) {a : ℝ} (hR : |a|≤R)
    (x e : ℝ) (p : Pair) (f : ℂ) (hf : ‖f‖≤coeffBound d x y R*(1+fluxSq p)) :
    ‖weight d x y a e p.1 p.2*f‖≤localMajor d x y R p := by
  let c:=gaussRate d y
  let s:=fluxSq p
  have C:0<c:=rate_pos hd hy
  have S:0≤s:=by unfold s fluxSq;positivity
  have R0:0≤R:=(abs_nonneg a).trans hR
  have K:0≤coeffBound d x y R:=by unfold coeffBound;positivity
  have H : 1+s≤(1+2/c)*Real.exp (c*s/2) := calc
    _≤(1+2/c)*(1+c*s/2):=by
      have E : (1+2/c)*(1+c*s/2)-(1+s)=2/c+c*s/2 := by field_simp [C.ne'];ring
      have F : 0≤2/c+c*s/2 := by positivity
      linarith only [E,F]
    _≤_:=mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (c*s/2)) (by positivity)
  rw [norm_mul]
  calc _≤(Real.exp (π*y*d*R^2)*Real.exp (-c*s))*(coeffBound d x y R*(1+s)) :=
      mul_le_mul (shifted_norm_bound hd hy hR x e p) hf (norm_nonneg _) (by positivity)
    _≤(Real.exp (π*y*d*R^2)*Real.exp (-c*s))*(coeffBound d x y R*((1+2/c)*Real.exp (c*s/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H K) (by positivity)
    _=_:=by
      unfold localMajor
      change _=coeffBound d x y R*Real.exp (π*y*d*R^2)*(1+2/c)*Real.exp (-(c/2)*s)
      rw [show -(c/2)*s=-c*s+c*s/2 by ring,Real.exp_add]
      ring
#print axioms shifted_norm_bound
#print axioms common_coeff_bounds
#print axioms major_for_insert
end AdS5CFT4.Localization.RamifiedTorus
