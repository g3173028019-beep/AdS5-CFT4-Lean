import AdS5CFT4.Gauge.STURotatingFourForm
/-! Actual first jets commute with the decoupling limit for the
gauge-subtracted four-form coefficients. The rational variable
H₀=r⁴ Δ_rot is nonsingular and positive. This computes the selected
electric five-form, not just a pointwise limit of potentials. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def geom(ell:Charge)(r:ℝ)(μ:Charge):ℝ:=r^4*rotDelta ell r μ
def rt(C S ε H:ℝ):ℝ:=sqrt (ε^4+S^2)/S*H/(ε^4*H+C)
def ra(C S ε li lam H:ℝ):ℝ:=C/(ε^4*H+C)*li*lam/S
theorem actual_rational_B4 {M S r:ℝ}(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}(unit:∑i,μ i^2=1)(ε:ℝ):
    continuousBt ell M S r μ ε=rt (M*S^2) S ε (geom ell r μ) ∧
    ∀i,continuousBa ell M S r μ ε i=ra (M*S^2) S ε (ell i) (μ i^2) (geom ell r μ):=by
  have Δ:=rotDelta_pos ell r unit
  have P:0<ε^4+M*S^2/(r^4*rotDelta ell r μ):=by positivity
  have G:0<ε^4*(r^4*rotDelta ell r μ)+M*S^2:=by positivity
  constructor
  · unfold continuousBt W rt geom
    rw [sq_sqrt P.le]
    field_simp [sp.ne',rp.ne',Δ.ne',P.ne',G.ne'] <;>ring
  · intro i
    unfold continuousBa W ra geom
    rw [sq_sqrt P.le]
    field_simp [sp.ne',rp.ne',Δ.ne',P.ne',G.ne'] <;>ring
def BtJet(C S ε H dH:ℝ):ℝ:=sqrt (ε^4+S^2)/S*C*dH/(ε^4*H+C)^2
def BaJet(C S ε li lam H dlam dH:ℝ):ℝ:=
  li/S*(C*dlam/(ε^4*H+C)-C*ε^4*lam*dH/(ε^4*H+C)^2)
theorem original_bt_jet {C S ε u H dH:ℝ}(cp:0<C)(sp:0<S)(hp:0<H){Hf:ℝ→ℝ}
    (D:HasDerivAt Hf dH u)(E:Hf u=H):
    HasDerivAt (fun x=>rt C S ε (Hf x)) (BtJet C S ε H dH) u:=by
  have P:0<ε^4*H+C:=by positivity
  unfold rt BtJet
  apply ((D.const_mul (sqrt (ε^4+S^2)/S)).div ((D.const_mul (ε^4)).add_const C)
    (by rw [E];exact P.ne')).congr_deriv
  rw [E]
  field_simp [sp.ne',P.ne'] <;>ring
theorem original_ba_jet {C S ε u li lam H dlam dH:ℝ}(cp:0<C)(sp:0<S)(hp:0<H)
    {Hf lamf:ℝ→ℝ}(D:HasDerivAt Hf dH u)(E:Hf u=H)(J:HasDerivAt lamf dlam u)(I:lamf u=lam):
    HasDerivAt (fun x=>ra C S ε li (lamf x) (Hf x)) (BaJet C S ε li lam H dlam dH) u:=by
  have P:0<ε^4*H+C:=by positivity
  unfold ra BaJet
  have A:=(hasDerivAt_const u C).div ((D.const_mul (ε^4)).add_const C) (by rw [E];exact P.ne')
  apply (((A.mul_const li).mul J).div_const S).congr_deriv
  simp only [Pi.div_apply]
  rw [E,I]
  field_simp [sp.ne',P.ne'] <;>ring
theorem actual_derivative_limits {C S H:ℝ}(cp:0<C)(sp:0<S)(hp:0<H)(dH li lam dlam:ℝ):
    Tendsto (fun ε=>BtJet C S ε H dH) (𝓝[>] (0:ℝ)) (𝓝 (dH/C)) ∧
    Tendsto (fun ε=>BaJet C S ε li lam H dlam dH) (𝓝[>] (0:ℝ)) (𝓝 (li*dlam/S)):=by
  have A:ContinuousAt (fun ε=>BtJet C S ε H dH) 0:=by unfold BtJet;fun_prop (disch := positivity)
  have B:ContinuousAt (fun ε=>BaJet C S ε li lam H dlam dH) 0:=by unfold BaJet;fun_prop (disch := positivity)
  have A0:BtJet C S 0 H dH=dH/C:=by
    unfold BtJet
    norm_num;rw [sqrt_sq sp.le];field_simp [cp.ne',sp.ne'] <;>ring
  have B0:BaJet C S 0 li lam H dlam dH=li*dlam/S:=by
    unfold BaJet
    norm_num;field_simp [cp.ne',sp.ne'] <;>ring
  exact ⟨A0 ▸ A.tendsto.mono_left nhdsWithin_le_nhds,B0 ▸ B.tendsto.mono_left nhdsWithin_le_nhds⟩
theorem geom_coeff {r:ℝ}(rp:0<r)(ell μ:Charge):
    geom ell r μ=P (qOf ell) r*(∑i:Fin 3,μ i^2/B (qOf ell) r i):=by
  unfold geom rotDelta
  rw [Hprod_P rp]
  simp_rw [Hi_B rp]
  norm_num [Fin.sum_univ_three]
  field_simp [rp.ne',(Bpos rp (q_nonneg ell) 0).ne',(Bpos rp (q_nonneg ell) 1).ne',(Bpos rp (q_nonneg ell) 2).ne'] <;>ring
def bcoef(ell:Charge)(L r:ℝ)(i:Fin 3):ℝ:=P (qOf ell) r/(L^4*B (qOf ell) r i)
theorem actual_throat_potential {L r:ℝ}(lp:0<L)(rp:0<r)(ell μ:Charge):
    throatBt ell L r μ=∑i:Fin 3,μ i^2*bcoef ell L r i:=by
  change geom ell r μ/L^4=_
  rw [geom_coeff rp]
  unfold bcoef
  simp only [Fin.sum_univ_three]
  ring
theorem measured_bcoef_jet {L r:ℝ}(lp:0<L)(rp:0<r)(ell:Charge)(i:Fin 3):
    HasDerivAt (fun u=>bcoef ell L u i)
      (2*r*(bsum (qOf ell) r-B (qOf ell) r i)/L^4) r:=by
  unfold bcoef
  apply ((P_jet rp (q_nonneg ell)).div ((B_jet (qOf ell) r i).const_mul (L^4))
      (by positivity [Bpos rp (q_nonneg ell) i])).congr_deriv
  have B0:=Bpos rp (q_nonneg ell) 0
  have B1:=Bpos rp (q_nonneg ell) 1
  have B2:=Bpos rp (q_nonneg ell) 2
  unfold P c w bsum
  fin_cases i <;>norm_num <;>field_simp [lp.ne',B0.ne',B1.ne',B2.ne'] <;>ring
theorem measured_radial_Bt_jet {L r:ℝ}(lp:0<L)(rp:0<r)(ell μ:Charge):
    HasDerivAt (fun u=>throatBt ell L u μ) (∑i:Fin 3,μ i^2*(2*r*(bsum (qOf ell) r-B (qOf ell) r i)/L^4)) r:=by
  have E:(fun u=>throatBt ell L u μ)=ᶠ[𝓝 r](fun u=>∑i:Fin 3,μ i^2*bcoef ell L u i):=by
    filter_upwards [isOpen_Ioi.mem_nhds (show r∈Ioi (0:ℝ) from rp)] with u hu
    exact actual_throat_potential lp hu ell μ
  apply HasDerivAt.congr_of_eventuallyEq _ E
  simp only [Fin.sum_univ_three]
  exact ((((measured_bcoef_jet lp rp ell 0).const_mul (μ 0^2)).fun_add
    ((measured_bcoef_jet lp rp ell 1).const_mul (μ 1^2))).fun_add
    ((measured_bcoef_jet lp rp ell 2).const_mul (μ 2^2)))
theorem measured_angular_Bt_jet {L r u:ℝ}(lp:0<L)(rp:0<r)(ell:Charge){μ:ℝ→Charge}{dμ:Charge}
    (J:∀i,HasDerivAt (fun x=>μ x i) (dμ i) u):
    HasDerivAt (fun x=>throatBt ell L r (μ x))
      (∑i:Fin 3,2*μ u i*dμ i*bcoef ell L r i) u:=by
  simp_rw [actual_throat_potential lp rp]
  simp only [Fin.sum_univ_three]
  apply ((((J 0).pow 2).mul_const (bcoef ell L r 0)).fun_add (((J 1).pow 2).mul_const (bcoef ell L r 1))).fun_add
    (((J 2).pow 2).mul_const (bcoef ell L r 2)) |>.congr_deriv
  norm_num <;>ring
theorem measured_angular_Ba_jet {L h u:ℝ}(ell:Charge){μ:ℝ→Charge}{dμ:Charge}
    (J:∀i,HasDerivAt (fun x=>μ x i) (dμ i) u)(i:Fin 3):
    HasDerivAt (fun x=>throatBa ell L h (μ x) i) (2*ell i*μ u i*dμ i/boost ell L h) u:=by
  unfold throatBa
  apply (((J i).pow 2).const_mul (ell i)).div_const (boost ell L h) |>.congr_deriv
  norm_num;ring
#print axioms actual_rational_B4
#print axioms original_bt_jet
#print axioms actual_derivative_limits
#print axioms measured_radial_Bt_jet
#print axioms measured_angular_Bt_jet
end AdS5CFT4.Gauge.STUUplift.Rot
