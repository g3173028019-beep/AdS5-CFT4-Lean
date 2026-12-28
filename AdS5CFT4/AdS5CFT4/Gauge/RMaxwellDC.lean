import AdS5CFT4.Gauge.RMaxwell

/-! # A globally regular, explicitly sourced DC Maxwell field
A_z=−Ev+B(H/r), the two-form itself rather than a horizon formula,
has exact constant radial boundary current. The regular profile is
normalized at the conformal boundary. Its static susceptibility and
conductivity then predict the diffusion coefficient, independently of QNMs. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent
open Complex Filter Real AdS5CFT4.Moduli.Black
open scoped Topology
def dcB (L H E x:ℝ):=E*L^2/(4*H)*(Real.log (1+x^2)-2*Real.log (1+x)-2*Real.arctan x)
def dcField (L H E r:ℝ):=dcB L H E (H/r)

theorem dcB_d (L H E:ℝ) {x:ℝ} (px:0≤x) :
    HasDerivAt (dcB L H E) (-E*L^2/(H*(1+x)*(1+x^2))) x := by
  have X:=hasDerivAt_id' x
  have h1:0<1+x:=by linarith
  have h2:0<1+x^2:=by positivity
  have a:=((X.pow 2).const_add 1).log h2.ne'
  have b:=(X.const_add 1).log h1.ne'
  have c:=Real.hasDerivAt_arctan x
  apply (((a.sub (b.const_mul 2)).sub (c.const_mul 2)).const_mul (E*L^2/(4*H))).congr_deriv
  simp only [Pi.pow_apply];field_simp [h1.ne',h2.ne'] <;> ring

theorem dcField_d {H r:ℝ} (hH:0<H) (hr:0<r) (L E:ℝ) :
    HasDerivAt (dcField L H E) (E*L^2*r/((r+H)*(r^2+H^2))) r := by
  have x:HasDerivAt (fun s:ℝ=>H/s) (-H/r^2) r := by
    apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv;ring
  apply ((dcB_d L H E (div_nonneg hH.le hr.le)).comp r x).congr_deriv
  have n:0<r+H:=by positivity
  have m:0<r^2+H^2:=by positivity
  field_simp [hH.ne',hr.ne',n.ne',m.ne'] <;> ring

theorem global_dc {L H:ℝ} (hL:0<L) (hH:0<H) (E g2:ℝ) :
    Tendsto (dcField L H E) atTop (𝓝 0) ∧
    ∀r:ℝ,H≤r→ -density L g2 r (lapse L H r) 0 ((deriv (dcField L H E) r:ℝ):ℂ) (-E) .r (.x 0)
      =((sigmaDC L H g2*E:ℝ):ℂ) := by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  constructor
  · change Tendsto (dcB L H E ∘ fun r:ℝ=>H/r) atTop (𝓝 0)
    have u:dcB L H E 0=0:=by simp [dcB]
    simpa only [u] using (dcB_d L H E (le_rfl:(0:ℝ)≤0)).continuousAt.tendsto.comp t
  · intro r hr;have pr:=hH.trans_le hr
    rw [(maxwell_rows hL pr ..).2.1,(dcField_d hH pr L E).deriv]
    have n:0<r+H:=by positivity
    have m:0<r^2+H^2:=by positivity
    unfold sigmaDC lapse;push_cast
    field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr pr.ne',
      show (r:ℂ)+H≠0 by exact_mod_cast n.ne',show (r:ℂ)^2+(H:ℂ)^2≠0 by exact_mod_cast m.ne'] <;> ring

theorem horizon_DC_unique {L H g2 E j:ℝ} (hL:0<L) (hH:0<H) (b:ℝ)
    (reg:-density L g2 H (lapse L H H) 0 b (-E) .r (.x 0)=(j:ℂ)) : j=sigmaDC L H g2*E := by
  rw [(maxwell_rows hL hH ..).2.1,show lapse L H H=0 by unfold lapse;field_simp [hH.ne'];ring] at reg
  apply Complex.ofReal_injective
  rw [←reg];unfold sigmaDC;push_cast;ring

theorem einstein_relation {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) :
    sigmaDC L H g2/chi L H g2=diffusion L H ∧ diffusion L H=1/(2*Real.pi*hawkingT L H) := by
  unfold sigmaDC chi diffusion hawkingT
  constructor <;> field_simp [hL.ne',hH.ne',hg.ne',Real.pi_ne_zero] <;> ring
#print axioms global_dc
#print axioms einstein_relation
end AdS5CFT4.Gauge.RCurrent
