import AdS5CFT4.Moduli.TrailingRetardedCurrent
/-! The constructed horizon-regular solution solves the original Fourier
Euler equation, including the temporal derivative of the time component
of the canonical current. The constitutive flux is differentiated on its
true open exterior. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Response
open Filter Set Volterra
open scoped Topology
theorem euler {L H β ω r:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(ext:rs H β<r)
    (h:‖sig L H β ω‖<1/4)(T:ℝ):
    HasDerivAt (mom T L H β ω) (-oscillate ω*(radialQ T L r:ℂ)*deriv (mode L H β ω) r) r:=by
  let R:=rs H β;let s:=sig L H β ω
  have rp:0<R:=rs_pos hh v;have rr:0<r:=rp.trans ext
  have rx:0<R/r:=div_pos rp rr
  have rx1:R/r≤1:=(div_le_one rr).mpr ext.le
  have dc:HasDerivAt (fun u:ℝ=>R/u) (-R/r^2) r:=by
    apply ((hasDerivAt_const r R).fun_div (hasDerivAt_id r) rr.ne').congr_deriv;simp
  have fDer:=((profile_deriv 2 s (R/r)).scomp r dc).deriv
  have jDer:=((momentum_deriv (2:Fin 5) s rx rx1).scomp r dc).const_mul ((radialQ T L R:ℂ)*oscillate ω)
  have eq:mom T L H β ω=ᶠ[𝓝 r] fun u=>((radialQ T L R:ℂ)*oscillate ω)*P 2 s (R/u):=by
    filter_upwards [lt_mem_nhds ext] with u hu
    have pu:=rp.trans hu
    have E:=actual_momentum hL hh v (div_pos rp pu) ((div_le_one pu).mpr hu.le) h T
    have Z:R/(R/u)=u:=by field_simp [rp.ne',pu.ne']
    change mom T L H β ω (R/(R/u))=_ at E;simpa [Z] using E
  apply (jDer.congr_of_eventuallyEq eq).congr_deriv
  change deriv (fun u:ℝ=>profile 2 s (R/u)) r=_ at fDer
  change _= -oscillate ω*(radialQ T L r:ℂ)*deriv (fun u:ℝ=>profile 2 s (R/u)) r
  rw [fDer];simp only [g,Complex.real_smul,show (2:Fin 5).val=2 from rfl,radialQ,B]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr rr.ne',Complex.ofReal_ne_zero.mpr hL.ne'] <;> ring
#print axioms euler
end AdS5CFT4.Moduli.Trailing.Response
