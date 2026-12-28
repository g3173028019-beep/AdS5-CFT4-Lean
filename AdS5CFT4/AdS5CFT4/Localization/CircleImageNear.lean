import AdS5CFT4.Localization.CircleImageScales
import AdS5CFT4.Localization.CircleImageDictionary
/-! # Actual center scaling vs the independent M2 throat
The previous pointwise tail estimate is now specialized to a
positive radial limit along every fixed transverse ray z=r u.
It gives a real punctured-limit theorem for the original image
series, including the constant asymptotically flat term. With
the supplied eleven-dimensional M2 metric warp powers, the
relative metric factors converge to those of the isolated
harmonic throat (no interchange of nonlinear metric averaging).
In that isolated throat compute the actual inverse-radius
coordinate and its derivative, yielding AdS4 radius R/2 and S7
radius R. The previously established flux quantization fixes
R^6=32π²N l_p^6, matching the k=1 Freund–Rubin dictionary of 4/3.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CircleImageNear
open CircleImageKernel CircleImageAverage CircleImageScales CircleImageFlux CircleImageDictionary

def along(p L u r:ℝ):ℝ:=r^(2*p)*physical p r L (r*u)
theorem along_scaled(p L u:ℝ){r:ℝ}(R:0<r)(L0:0<L):
    along p L u r=normalized p (L/r) (r*u/L):=by
  unfold along
  have E:=actual_scaling p R L0 (r*u/L)
  rw [show L*(r*u/L)=r*u by field_simp] at E
  rw [E,←mul_assoc,←Real.rpow_add R,show 2*p+ -2*p=0 by ring,Real.rpow_zero,one_mul]
theorem along_bound{p L u r:ℝ}(P:1 ≤ p)(L0:0<L)(U:0 ≤ u)(R:0<r)(H:r*u ≤ L/2):
    unit p u ≤ along p L u r ∧ along p L u r ≤ unit p u+3*mass1 p*r/(2*L):=by
  rw [along_scaled p L u R L0]
  have B:0 ≤ r*u/L:=by positivity
  have D:r*u/L ≤ 1/2:=(div_le_iff₀ L0).2 (by linarith)
  have Q:=near_tail P (div_pos L0 R) B D
  have E:scaled p (L/r) (r*u/L)=unit p u:=by
    unfold scaled
    congr 1
    field_simp [R.ne',L0.ne']
  rw [E,show 3*mass1 p/(2*(L/r))=3*mass1 p*r/(2*L) by field_simp [L0.ne',R.ne'] <;> ring] at Q
  exact ⟨by linarith [Q.1],by linarith [Q.2]⟩

theorem actual_center_limit{p L u:ℝ}(P:1 ≤ p)(L0:0<L)(U:0 ≤ u):
    Tendsto (along p L u) (𝓝[>] (0:ℝ)) (𝓝 (unit p u)):=by
  have T:Tendsto (fun r:ℝ↦r*u) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun r:ℝ↦r*u):=by fun_prop
    simpa using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
  have B:∀ᶠ r in 𝓝[>] (0:ℝ),0<r∧r*u ≤ L/2:=by
    filter_upwards [self_mem_nhdsWithin,T.eventually_lt_const (show 0<L/2 by positivity)] with r R Q
    exact ⟨R,Q.le⟩
  have H:∀ᶠ r in 𝓝[>] (0:ℝ),unit p u ≤ along p L u r∧along p L u r ≤ unit p u+3*mass1 p*r/(2*L):=
    B.mono fun r R↦along_bound P L0 U R.1 R.2
  have D:Tendsto (fun r:ℝ↦unit p u+3*mass1 p*r/(2*L)) (𝓝[>] (0:ℝ)) (𝓝 (unit p u)):=by
    have C:Continuous (fun r:ℝ↦unit p u+3*mass1 p*r/(2*L)):=by fun_prop
    simpa using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds D (H.mono fun _ h↦h.1) (H.mono fun _ h↦h.2)

def M2flat(C L u r:ℝ):ℝ:=1+images 3 C r L (r*u)
def localRadius(u r:ℝ):ℝ:=r*Real.sqrt (1+u^2)
/-- Actual physical radial profile scaled by sixth power of total
distance, not by the noncompact transverse coordinate alone. -/
theorem physical_M2_center{C L u:ℝ}(L0:0<L)(U:0 ≤ u):
    Tendsto (fun r:ℝ↦(localRadius u r)^6*M2flat C L u r) (𝓝[>] (0:ℝ)) (𝓝 C):=by
  have K(r:ℝ):localRadius u r^6*M2flat C L u r=
      (1+u^2)^3*(r^6+C*along 3 L u r):=by
    unfold localRadius M2flat images along
    rw [mul_pow,show Real.sqrt (1+u^2)^6=(1+u^2)^3 by
      rw [show (6:ℕ)=2*3 by norm_num,pow_mul,Real.sq_sqrt (by positivity)]]
    rw [show (2*(3:ℝ))=6 by norm_num,Real.rpow_ofNat]
    ring
  have T:=actual_center_limit (p:=3) (by norm_num) L0 U
  have V:Tendsto (fun r:ℝ↦r^6) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun r:ℝ↦r^6):=by fun_prop
    simpa using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
  have H:=(V.add (T.const_mul C)).const_mul ((1+u^2)^3)
  rw [zero_add] at H
  have E:(1+u^2)^3*(C*unit 3 u)=C:=by
    unfold CircleImageKernel.unit
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
    field_simp (disch:=positivity)
    <;>ring
  rw [E] at H
  exact H.congr' (Filter.Eventually.of_forall fun r↦(K r).symm)

def isolatedH(R ρ:ℝ):ℝ:=(R/ρ)^6
def warpParallel(H:ℝ):ℝ:=H^(-2/3:ℝ)
def warpTransverse(H:ℝ):ℝ:=H^(1/3:ℝ)
theorem flat_positive{C L u r:ℝ}(C0:0<C)(R:0<r):0<M2flat C L u r:=by
  unfold M2flat images physical
  have B:0≤∑'n:ℤ,kernel 3 r (r*u+L*n):=tsum_nonneg fun n↦by unfold kernel;positivity
  linarith only [mul_nonneg C0.le B]
theorem actual_relative_warps{C L u:ℝ}(C0:0<C)(L0:0<L)(U:0≤u):
    Tendsto (fun r:ℝ↦warpParallel (M2flat C L u r)/(localRadius u r)^4)
      (𝓝[>] (0:ℝ)) (𝓝 (C^(-2/3:ℝ))) ∧
    Tendsto (fun r:ℝ↦warpTransverse (M2flat C L u r)*(localRadius u r)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (C^(1/3:ℝ))):=by
  have T:=physical_M2_center (C:=C) L0 U
  constructor
  · apply (T.rpow_const (p:= -2/3) (Or.inl C0.ne')).congr'
    filter_upwards [self_mem_nhdsWithin] with r R
    have R0:0<r:=R
    have P:0<localRadius u r:=by unfold localRadius;positivity
    unfold warpParallel
    rw [Real.mul_rpow (by positivity) (flat_positive C0 R0).le,
      ←Real.rpow_natCast (localRadius u r) 6,←Real.rpow_mul P.le,
      show ((6:ℕ):ℝ)*(-2/3)= -(4:ℝ) by norm_num,
      Real.rpow_neg P.le,Real.rpow_ofNat]
    ring
  · apply (T.rpow_const (p:=1/3) (Or.inl C0.ne')).congr'
    filter_upwards [self_mem_nhdsWithin] with r R
    have R0:0<r:=R
    have P:0<localRadius u r:=by unfold localRadius;positivity
    unfold warpTransverse
    rw [Real.mul_rpow (by positivity) (flat_positive C0 R0).le,
      ←Real.rpow_natCast (localRadius u r) 6,←Real.rpow_mul P.le,
      show ((6:ℕ):ℝ)*(1/3)=2 by norm_num,Real.rpow_two]
    ring

def poincareZ(R ρ:ℝ):ℝ:=R^3/(2*ρ^2)
theorem actual_coordinate_derivative(R:ℝ){ρ:ℝ}(P:0<ρ):
    HasDerivAt (poincareZ R) (-R^3/ρ^3) ρ:=by
  have A:2*ρ^2≠0:=by positivity
  have D:=(hasDerivAt_const ρ (R^3)).div (((hasDerivAt_id' ρ).pow 2).const_mul 2) A
  unfold poincareZ
  convert D using 1
  norm_num [Pi.pow_apply]
  field_simp [P.ne'] <;> ring
theorem isolated_warps{R ρ:ℝ}(R0:0<R)(P:0<ρ):
    warpParallel (isolatedH R ρ)=(ρ/R)^4 ∧ warpTransverse (isolatedH R ρ)=(R/ρ)^2:=by
  have A:0<R/ρ:=div_pos R0 P
  unfold warpParallel warpTransverse isolatedH
  constructor
  · rw [←Real.rpow_natCast (R/ρ) 6,←Real.rpow_mul A.le]
    rw [show ((6:ℕ):ℝ)*(-2/3)= -(4:ℝ) by norm_num,Real.rpow_neg A.le,Real.rpow_ofNat]
    field_simp [R0.ne',P.ne']
  · rw [←Real.rpow_natCast (R/ρ) 6,←Real.rpow_mul A.le]
    rw [show ((6:ℕ):ℝ)*(1/3)=2 by norm_num,Real.rpow_two]
theorem genuine_throat_coefficients{R ρ:ℝ}(R0:0<R)(P:0<ρ):
    warpParallel (isolatedH R ρ)=(R/2)^2/(poincareZ R ρ)^2 ∧
    warpTransverse (isolatedH R ρ)=(R/2)^2/(poincareZ R ρ)^2*(deriv (poincareZ R) ρ)^2 ∧
    warpTransverse (isolatedH R ρ)*ρ^2=R^2:=by
  rw [(isolated_warps R0 P).1,(isolated_warps R0 P).2,(actual_coordinate_derivative R P).deriv]
  unfold poincareZ
  refine ⟨?_,?_,?_⟩ <;> field_simp [R0.ne',P.ne'] <;> ring
#print axioms actual_center_limit
#print axioms physical_M2_center
#print axioms actual_relative_warps
#print axioms genuine_throat_coefficients
end AdS5CFT4.Localization.CircleImageNear
