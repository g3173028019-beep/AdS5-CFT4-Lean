import AdS5CFT4.Moduli.D3ShellShearAngularBinding
import AdS5CFT4.Moduli.D3ShellShearSource
/-! Existence of selected positive-frequency physical shell TT
candidates in both radial parity classes. The earlier actual
regular scalar root constructions now obey the independently
derived true 10d Einstein shear operator and Israel stress jump. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Filter Set
open scoped Topology

def refInside(R k:ℝ):ℝ→ℝ:=insideProfile R (refU 0 k)
def refOutside(R k σ:ℝ):ℝ→ℝ:=exteriorProfile R (fun x=>σ*refU 0 k x)
def refInsideSlope(R k:ℝ):ℝ→ℝ:=insideSlope R (refU 0 k) (refD 0 k)
def refOutsideSlope(R k σ:ℝ):ℝ→ℝ:=exteriorSlope R (fun x=>σ*refU 0 k x) (fun x=>σ*refD 0 k x)

theorem ref_inside_deriv {R:ℝ}(Rp:0<R)(k:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (refInside R k) (refInsideSlope R k r) r:=
  inside_first Rp rp (refU_jet 0 k (r/R))

theorem ref_outside_deriv {R:ℝ}(Rp:0<R)(k σ:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (refOutside R k σ) (refOutsideSlope R k σ r) r:=
  exterior_first rp ((refU_jet 0 k (R/r)).const_mul σ)

theorem ref_inside_second_reg {R:ℝ}(Rp:0<R)(k:ℝ){r:ℝ}(rp:0<r):
    DifferentiableAt ℝ (deriv (refInside R k)) r:=by
  have J:=inside_second Rp rp (refU_jet 0 k (r/R)) (refU_second 0 k (r/R))
  have E':(deriv (refInside R k))=ᶠ[𝓝 r]refInsideSlope R k:=by
    filter_upwards [Ioi_mem_nhds rp] with x xp
    exact (ref_inside_deriv Rp k xp).deriv
  exact J.differentiableAt.congr_of_eventuallyEq E'

theorem ref_outside_second_reg {R:ℝ}(Rp:0<R)(k σ:ℝ){r:ℝ}(rp:0<r):
    DifferentiableAt ℝ (deriv (refOutside R k σ)) r:=by
  have J:=exterior_second rp ((refU_jet 0 k (R/r)).const_mul σ) ((refU_second 0 k (R/r)).const_mul σ)
  have E:(deriv (refOutside R k σ))=ᶠ[𝓝 r]refOutsideSlope R k σ:=by
    filter_upwards [Ioi_mem_nhds rp] with x xp
    exact (ref_outside_deriv Rp k σ xp).deriv
  exact J.differentiableAt.congr_of_eventuallyEq E

theorem actual_positive_TT_candidates {Q R:ℝ}(qp:0<Q)(Rp:0<R)(σ:ℝ)(σh:σ=1∨σ= -1):
    ∃ k>0,let ω:=sqrt (physicalMassSq Q R k)
      0<ω ∧ (∃x∈Ioo (0:ℝ) R,refInside R k x≠0) ∧
      (∀t r,0 < r → r<R → traceFreeOp (shellA Q R) (harmonicMode (refInside R k) ω) t r=0) ∧
      (∀t r,R<r → traceFreeOp (shellA Q R) (harmonicMode (refOutside R k σ) ω) t r=0) ∧
      (∀t,harmonicMode (refInside R k) ω t R=harmonicMode (refOutside R k σ) ω t R) ∧
      (∀t ε,ε≠0→Israel.shearJunction 0 Q R (harmonicMode (refOutside R k σ) ω t)
        (harmonicMode (refInside R k) ω t) ε=Israel.junction 0 Q R):=by
  obtain ⟨k,kp,H⟩:=actual_physical_modes qp Rp 0 σ σh
  dsimp only at H
  obtain ⟨pm,nonzero,left,right,join,flux⟩:=H
  let ω:=sqrt (physicalMassSq Q R k)
  have wp:0<ω:=sqrt_pos.mpr pm
  have w2:ω^2=physicalMassSq Q R k:=sq_sqrt pm.le
  refine ⟨k,kp,wp,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,nz⟩:=nonzero
    have xp:0<x:=hx.1
    have p:0<R*x:=mul_pos Rp xp
    have e:(R*x)/R=x:=by field_simp
    refine ⟨R*x,⟨p,by nlinarith [mul_pos Rp (sub_pos.mpr hx.2)]⟩,?_⟩
    unfold refInside insideProfile
    rw [e]
    unfold inReduced
    exact div_ne_zero nz (by positivity)
  · intro t r rp ri
    rw [actual_shear_scalar_endpoint qp Rp rp (refInside R k) ω t
      ((eventually_gt_nhds rp).mono (fun s sp=>(ref_inside_deriv Rp k sp).differentiableAt))
      (ref_inside_second_reg Rp k rp),w2]
    have H:=left r rp ri
    unfold refInside
    rw [H,mul_zero]
  · intro t r ri
    have rp:=Rp.trans ri
    rw [actual_shear_scalar_endpoint qp Rp rp (refOutside R k σ) ω t
      ((eventually_gt_nhds rp).mono (fun s sp=>(ref_outside_deriv Rp k σ sp).differentiableAt))
      (ref_outside_second_reg Rp k σ rp),w2]
    have H:=right r ri
    unfold refOutside
    rw [H,mul_zero]
  · intro t
    unfold harmonicMode refInside refOutside
    rw [join]
  · intro t ε en
    have ho:HasDerivAt (harmonicMode (refOutside R k σ) ω t)
      (refOutsideSlope R k σ R*cos (ω*t)) R:=
      (ref_outside_deriv Rp k σ Rp).mul_const _
    have hi:HasDerivAt (harmonicMode (refInside R k) ω t)
      (refInsideSlope R k R*cos (ω*t)) R:=
      (ref_inside_deriv Rp k Rp).mul_const _
    have hp:Israel.shellValue 0 Q R>0:=Israel.shell_value_pos (by norm_num) qp Rp
    refine (Israel.actual_shear_match_iff hp Rp _ _ en ho hi).mpr ?_
    unfold refOutsideSlope refInsideSlope
    rw [mul_left_cancel₀ (pow_ne_zero 5 Rp.ne') flux]

#print axioms ref_inside_second_reg
#print axioms actual_positive_TT_candidates
end AdS5CFT4.Moduli.UniformShell.Shear
