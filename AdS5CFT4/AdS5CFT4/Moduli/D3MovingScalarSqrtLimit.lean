import AdS5CFT4.Moduli.D3MovingScalarDetExpansion

/-! A real quadratic square-root limit with an honest continuous
remainder. Positivity is retained on a full small neighbourhood
of the timelike physical background. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Real Filter Set
open scoped Topology

theorem actual_sqrt_second {s:ℝ}(sp:0<s)(l:ℝ)(R:ℝ→ℝ)(Rc:ContinuousAt R 0):
    Tendsto (fun e:ℝ=>(sqrt (s+e*l+e^2*R e)-sqrt s-e*l/(2*sqrt s))/e^2)
      (𝓝[≠]0) (𝓝 (R 0/(2*sqrt s)-l^2/(8*(sqrt s)^3))):=by
  let d:=fun e:ℝ=>s+e*l+e^2*R e
  have D:ContinuousAt d 0:=by unfold d;fun_prop
  have D0:d 0=s:=by simp [d]
  have K:∀ᶠ e in 𝓝[≠](0:ℝ),0<d e:=
    nhdsWithin_le_nhds (D.tendsto.eventually (lt_mem_nhds (show 0<d 0 by rw [D0];exact sp)))
  let g:=fun e:ℝ=>R e/(sqrt (d e)+sqrt s)-l*(l+e*R e)/(2*sqrt s*(sqrt (d e)+sqrt s)^2)
  have P:0<sqrt s:=sqrt_pos.mpr sp
  have C:ContinuousAt g 0:=by
    unfold g
    have A:ContinuousAt (fun e=>sqrt (d e)+sqrt s) 0:=D.sqrt.add continuousAt_const
    have N:ContinuousAt (fun e=>l*(l+e*R e)) 0:=
      ((continuousAt_id.mul Rc).const_add l).const_mul l
    have O:ContinuousAt (fun e=>2*sqrt s*(sqrt (d e)+sqrt s)^2) 0:=
      (A.pow 2).const_mul (2*sqrt s)
    have A0:sqrt (d 0)+sqrt s≠0:=by rw [D0];positivity
    have O0:2*sqrt s*(sqrt (d 0)+sqrt s)^2≠0:=by rw [D0];positivity
    exact (Rc.div A A0).sub (N.div O O0)
  have G:g 0=R 0/(2*sqrt s)-l^2/(8*(sqrt s)^3):=by
    simp [g,D0]
    ring
  rw [←G]
  apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [K,self_mem_nhdsWithin] with e hp hn
  have nz:e≠0:=hn
  let w:=sqrt (d e)
  have wp:0≤w:=sqrt_nonneg _
  have W:0<w+sqrt s:=add_pos_of_nonneg_of_pos wp P
  have E:(w-sqrt s)*(w+sqrt s)=e*l+e^2*R e:=by
    rw [show (w-sqrt s)*(w+sqrt s)=w^2-(sqrt s)^2 by ring]
    rw [show w^2=d e from sq_sqrt hp.le,sq_sqrt sp.le]
    unfold d
    ring
  have F:w-sqrt s=e*(l+e*R e)/(w+sqrt s):=(eq_div_iff W.ne').mpr (by linear_combination E)
  change g e=(w-sqrt s-e*l/(2*sqrt s))/e^2
  unfold g
  change R e/(w+sqrt s)-l*(l+e*R e)/(2*sqrt s*(w+sqrt s)^2)=_
  have J:l/(w+sqrt s)-l/(2*sqrt s)= -l*(w-sqrt s)/(2*sqrt s*(w+sqrt s)):=by
    field_simp [W.ne',P.ne'];ring
  calc
    _=R e/(w+sqrt s)+(l/(w+sqrt s)-l/(2*sqrt s))/e:=by
      rw [J,F]
      field_simp [W.ne',P.ne',nz];ring
    _=_:=by
      rw [F]
      field_simp [W.ne',P.ne',nz]
      ring

#print axioms actual_sqrt_second
end AdS5CFT4.Moduli.MovingScalar
