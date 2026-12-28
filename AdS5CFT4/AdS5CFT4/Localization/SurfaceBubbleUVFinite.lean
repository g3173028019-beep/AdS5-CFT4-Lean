import AdS5CFT4.Localization.SurfaceBubbleUVPolynomial
/-! Actual arbitrary finite-center UV asymptotic of the
reference-subtracted bubbling master potential Φ=z/y².
Mass and dipole constraints are essential, not inferred
from simply deleting the lower terms of a series. -/
noncomputable section
open Finset Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleUV
open SurfaceBubble
variable {ι:Type*}[Fintype ι]

def bdot(vx vy X Y:ℝ):ℝ:=vx*X+vy*Y
def radial(X Y:ℝ):ℝ:=X^2+Y^2
def fieldDiff(a X Y:ι → ℝ)(vx vy c t:ℝ):ℝ:=
    (∑i,source (a i) (physicalU (X i) (Y i) vx vy t) (physicalY c t)/(physicalY c t)^2)-
      source 1 (physicalU 0 0 vx vy t) (physicalY c t)/(physicalY c t)^2

def scaledDiff(a X Y:ι → ℝ)(vx vy c t:ℝ):ℝ:=
    (∑i,kernel (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t)-kernel 1 0 0 c t
def moment2(a X Y:ι → ℝ)(vx vy c:ℝ):ℝ:=
    (∑i,(a i)^2*q2 (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c)-q2 1 0 0 c
def moment3(a X Y:ι → ℝ)(vx vy c:ℝ):ℝ:=
    (∑i,(a i)^2*q3 (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c)-q3 1 0 0 c
def wholeError(a X Y:ι → ℝ)(vx vy c t:ℝ):ℝ:=
    (∑i,kernelError (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t)-kernelError 1 0 0 c t

theorem physical_eq(a X Y:ι → ℝ)(vx vy c:ℝ)(C:0<c)(U:vx^2+vy^2+c^2=1):
    ∀ᶠt:ℝ in 𝓝[>] (0:ℝ),fieldDiff a X Y vx vy c t=t^4*scaledDiff a X Y vx vy c t:=by
  have E:∀ᶠt:ℝ in 𝓝 0,∀i,0<D (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t ∧
      0<A (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t:=by
    apply eventually_all.mpr
    intro i;exact localPositive _ _ _ _
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds E,
    mem_nhdsWithin_of_mem_nhds (localPositive 1 0 0 c)] with t T H J
  have T0:t ≠ 0:=ne_of_gt T
  have W:∀i, source (a i) (physicalU (X i) (Y i) vx vy t) (physicalY c t)/(physicalY c t)^2=
      t^4*kernel (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t:=by
    intro i;exact actual_scaled_source _ _ _ _ _ _ _ T0 C U (H i).1 (H i).2
  have V:source 1 (physicalU 0 0 vx vy t) (physicalY c t)/(physicalY c t)^2=
      t^4*kernel 1 0 0 c t:=by
    have K:=actual_scaled_source 1 0 0 vx vy c t T0 C U
    simp only [mul_zero,add_zero,zero_pow (by decide:2 ≠ 0)] at K
    exact K J.1 J.2
  unfold fieldDiff scaledDiff
  simp_rw [W,V,←mul_sum,mul_sub]

theorem dipole_zero(a X Y:ι → ℝ)(vx vy:ℝ)
    (GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    ∑i,(a i)^2*bdot vx vy (X i) (Y i)=0:=by
  unfold bdot
  have E(i:ι):(a i)^2*(vx*X i+vy*Y i)=vx*((a i)^2*X i)+vy*((a i)^2*Y i):=by ring
  simp_rw [E,sum_add_distrib,←mul_sum,GX,GY,mul_zero,add_zero]

theorem whole_exact(a X Y:ι → ℝ)(vx vy c:ℝ)(M:∑i,(a i)^2=1)
    (GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    ∀ᶠt:ℝ in 𝓝 0,scaledDiff a X Y vx vy c t=
      t^2*moment2 a X Y vx vy c+t^3*moment3 a X Y vx vy c+t^4*wholeError a X Y vx vy c t:=by
  have H:∀ᶠt:ℝ in 𝓝 0,∀i,kernel (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t=
      (a i)^2*Q (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t+
      t^4*kernelError (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t:=by
    apply eventually_all.mpr
    intro i;exact eventual_exact _ _ _ _
  filter_upwards [H,eventual_exact 1 0 0 c] with t E F
  unfold scaledDiff moment2 moment3 wholeError
  rw [F]
  simp_rw [E,Q,mul_add,mul_one,sum_add_distrib,←mul_sum]
  -- Gather coefficients before using the dipole constraint.
  have G:∑i,(a i)^2*q1 (bdot vx vy (X i) (Y i))=0:=by
    unfold q1
    have A(i:ι):(a i)^2*(4*bdot vx vy (X i) (Y i))=4*((a i)^2*bdot vx vy (X i) (Y i)):=by ring
    simp_rw [A,←mul_sum,dipole_zero a X Y vx vy GX GY,mul_zero]
  have W(j:ℕ)(f:ι → ℝ):
      ∑i,(a i)^2*(f i*t^j)=(∑i,(a i)^2*f i)*t^j:=by
    simp_rw [←mul_assoc,sum_mul]
  simp only [W,M,G,q1,mul_zero,zero_mul,add_zero,pow_one,one_pow]
  ring_nf
  simp_rw [←sum_mul,dipole_zero a X Y vx vy GX GY,zero_mul,add_zero]

theorem error_cont(a X Y:ι → ℝ)(vx vy c:ℝ):ContinuousAt (wholeError a X Y vx vy c) 0:=by
  unfold wholeError
  classical
  have E(s:Finset ι):ContinuousAt (fun t:ℝ=>∑i∈s,kernelError (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c t) 0:=by
    induction s using Finset.induction_on with
    | empty=>simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ=> (0:ℝ)) 0)
    | insert i s H IH=>
      simp only [sum_insert H]
      exact (kernelError_cont (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c).add IH
  exact (E univ).sub (kernelError_cont 1 0 0 c)

theorem actual_asymptotic(a X Y:ι → ℝ)(vx vy c:ℝ)(C:0<c)(U:vx^2+vy^2+c^2=1)
    (M:∑i,(a i)^2=1)(GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    ∀ᶠt:ℝ in 𝓝[>] (0:ℝ),fieldDiff a X Y vx vy c t=
      t^6*moment2 a X Y vx vy c+t^7*moment3 a X Y vx vy c+t^8*wholeError a X Y vx vy c t:=by
  filter_upwards [physical_eq a X Y vx vy c C U,
    mem_nhdsWithin_of_mem_nhds (whole_exact a X Y vx vy c M GX GY)] with t H J
  rw [H,J]
  ring

theorem actual_quadrupole(a X Y:ι → ℝ)(vx vy c:ℝ)(C:0<c)(U:vx^2+vy^2+c^2=1)
    (M:∑i,(a i)^2=1)(GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    Tendsto (fun t:ℝ=>fieldDiff a X Y vx vy c t/t^6) (𝓝[>] (0:ℝ))
      (𝓝 (moment2 a X Y vx vy c)):=by
  have E:ContinuousAt (fun t:ℝ=>moment2 a X Y vx vy c+t*moment3 a X Y vx vy c+
      t^2*wholeError a X Y vx vy c t) 0:=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
      ((continuousAt_id.pow 2).mul (error_cont a X Y vx vy c)))
  have H:=E.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simp only [zero_mul,zero_pow (by decide:2 ≠ 0),add_zero] at H
  apply H.congr'
  filter_upwards [actual_asymptotic a X Y vx vy c C U M GX GY,self_mem_nhdsWithin] with t J T
  rw [J];field_simp [ne_of_gt (Set.mem_Ioi.mp T)] <;> ring

theorem actual_octupole(a X Y:ι → ℝ)(vx vy c:ℝ)(C:0<c)(U:vx^2+vy^2+c^2=1)
    (M:∑i,(a i)^2=1)(GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    Tendsto (fun t:ℝ=>(fieldDiff a X Y vx vy c t-t^6*moment2 a X Y vx vy c)/t^7)
      (𝓝[>] (0:ℝ)) (𝓝 (moment3 a X Y vx vy c)):=by
  have E:ContinuousAt (fun t:ℝ=>moment3 a X Y vx vy c+t*wholeError a X Y vx vy c t) 0:=
    continuousAt_const.add (continuousAt_id.mul (error_cont a X Y vx vy c))
  have H:=E.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simp only [zero_mul,add_zero] at H
  apply H.congr'
  filter_upwards [actual_asymptotic a X Y vx vy c C U M GX GY,self_mem_nhdsWithin] with t J T
  rw [J];field_simp [ne_of_gt (Set.mem_Ioi.mp T)] <;> ring

#print axioms actual_asymptotic
#print axioms actual_quadrupole
#print axioms actual_octupole
end AdS5CFT4.Localization.SurfaceBubbleUV
