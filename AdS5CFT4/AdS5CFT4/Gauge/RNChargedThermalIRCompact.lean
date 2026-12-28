import AdS5CFT4.Gauge.RNChargedThermalIRKG
/-! True compact radial chart x=(y−b)/(y+b), 0<x<1 outside
the finite-temperature AdS₂ horizon. In EF variables no formal
singular Schwarzschild ingoing phase is imposed. The complex
index h is a combined charge/gauge-weight exponent; Δ=h+ic
satisfies the physical shifted AdS₂ BF indicial equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Complex Real Filter Set
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open scoped Topology

def xc(b y:ℝ):ℝ:=(y-b)/(y+b)
def xc1(b y:ℝ):ℝ:=2*b/(y+b)^2
def xc2(b y:ℝ):ℝ:= -4*b/(y+b)^3
theorem chart {b y:ℝ}(hb:0<b)(hy:b<y):
    0<xc b y ∧ xc b y<1:=by
  have D:0<y+b:=by linarith
  unfold xc
  exact ⟨div_pos (sub_pos.mpr hy) D,(div_lt_one D).mpr (by linarith)⟩

theorem chart_jets {b y:ℝ}(D:0<y+b):
    HasDerivAt (xc b) (xc1 b y) y ∧ HasDerivAt (xc1 b) (xc2 b y) y:=by
  constructor
  · unfold xc xc1
    apply (((hasDerivAt_id' y).sub_const b).div ((hasDerivAt_id' y).add_const b) D.ne').congr_deriv
    field_simp [D.ne'] <;>ring
  · unfold xc1 xc2
    apply ((hasDerivAt_const y (2*b)).div (((hasDerivAt_id' y).add_const b).pow 2)
      (sq_pos_of_pos D).ne').congr_deriv
    norm_num
    field_simp [D.ne'] <;>ring

def sigma(L b:ℝ)(s:ℂ):ℂ:=(radius2 L/b:ℝ)*s
def compactOp(m e:ℝ)(σ:ℂ)(x:ℝ)(Q Q1 Q2:ℂ):ℂ:=
  (x*(1-x):ℝ)*Q2+((1+σ)*(1-(x:ℂ))-2*I*(e:ℝ)*(x:ℂ))*Q1-
    ((m:ℂ)+I*(e:ℝ))/(1-(x:ℂ))*Q

theorem actual_compact {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E q m2:ℝ)
    (s Q Q1 Q2:ℂ):
    (radius2 L:ℝ)*radialOp L b E q m2 y s Q ((xc1 b y:ℝ)*Q1)
       ((xc2 b y:ℝ)*Q1+(xc1 b y^2:ℝ)*Q2)=
      (1-xc b y:ℝ)*compactOp (radius2 L*m2) (q*E*radius2 L) (sigma L b s) (xc b y) Q Q1 Q2:=by
  have D:0<y+b:=by linarith
  have C:1-xc b y>0:=sub_pos.mpr (chart hb hy).2
  have R:radius2 L≠0:=by unfold radius2;positivity
  have Dr:(y:ℂ)+(b:ℂ)≠0:=by exact_mod_cast D.ne'
  have Er:1-xc b y=2*b/(y+b):=by unfold xc;field_simp [D.ne'] <;>ring
  have F:1-(xc b y:ℂ)=(2*b/(y+b):ℝ):=by exact_mod_cast Er
  unfold radialOp fIR compactOp sigma
  rw [F]
  unfold xc xc1 xc2 covFreq
  push_cast
  field_simp [ofReal_ne_zero.mpr R,ofReal_ne_zero.mpr hb.ne',Dr] <;>ring

def indicial(m e:ℝ)(h:ℂ):ℂ:=h*(h-1)+2*I*(e:ℝ)*h-((m:ℂ)+I*(e:ℝ))
theorem indicial_BF(m e:ℝ)(Δ:ℂ):
    indicial m e (Δ-I*(e:ℝ))=Δ*(Δ-1)-((m-e^2:ℝ):ℂ):=by
  unfold indicial
  push_cast
  linear_combination -(e:ℂ)^2*I_sq

def base(h:ℂ)(x:ℝ):ℂ:=Complex.exp (h*(Real.log (1-x):ℂ))
def liftMode(h:ℂ)(F:ℝ→ℂ)(x:ℝ):ℂ:=base h x*F x
def lift1(h:ℂ)(F F1:ℝ→ℂ)(x:ℝ):ℂ:=
  base h x*(F1 x-h/(1-(x:ℂ))*F x)
def lift2(h:ℂ)(x:ℝ)(F F1 F2:ℂ):ℂ:=
  base h x*(F2-2*h/(1-(x:ℂ))*F1+h*(h-1)/(1-(x:ℂ))^2*F)

theorem base_jet(h:ℂ){x:ℝ}(hx:x<1):
    HasDerivAt (base h) (-h/(1-(x:ℂ))*base h x) x:=by
  have P:0<1-x:=sub_pos.mpr hx
  unfold base
  have D:=(((hasDerivAt_id' x).const_sub 1).log P.ne').ofReal_comp.const_mul h
  apply D.cexp.congr_deriv
  push_cast
  ring

theorem lift_jets(h:ℂ){x:ℝ}(hx:x<1){F F1:ℝ→ℂ}{F2:ℂ}
    (d:HasDerivAt F (F1 x) x)(d1:HasDerivAt F1 F2 x):
    HasDerivAt (liftMode h F) (lift1 h F F1 x) x ∧
    HasDerivAt (lift1 h F F1) (lift2 h x (F x) (F1 x) F2) x:=by
  have H:1-(x:ℂ)≠0:=by exact_mod_cast (show (1-x:ℝ)≠0 from (sub_pos.mpr hx).ne')
  constructor
  · apply ((base_jet h hx).fun_mul d).congr_deriv
    unfold lift1
    ring
  · have D:HasDerivAt (fun t:ℝ=>h/(1-(t:ℂ))) (h/(1-(x:ℂ))^2) x:=by
      apply ((hasDerivAt_const x h).div (((hasDerivAt_id' x).ofReal_comp).const_sub 1) H).congr_deriv
      simp only [Complex.ofReal_one]
      ring
    apply ((base_jet h hx).fun_mul (d1.fun_sub (D.fun_mul d))).congr_deriv
    unfold lift2
    field_simp [H] <;>ring

def gaussOp(h:ℂ)(e:ℝ)(σ:ℂ)(x:ℝ)(F F1 F2:ℂ):ℂ:=
  (x*(1-x):ℝ)*F2+((1+σ)-(2*h+σ+2*I*(e:ℝ)+1)*(x:ℂ))*F1-
    h*(h+σ+2*I*(e:ℝ))*F

theorem actual_gauss_factor {m e:ℝ}{h σ:ℂ}{x:ℝ}(hx:x<1)
    (hh:indicial m e h=0)(F F1 F2:ℂ):
    compactOp m e σ x (base h x*F) (base h x*(F1-h/(1-(x:ℂ))*F))
       (lift2 h x F F1 F2)=base h x*gaussOp h e σ x F F1 F2:=by
  have H:1-(x:ℂ)≠0:=by exact_mod_cast (show (1-x:ℝ)≠0 from (sub_pos.mpr hx).ne')
  unfold compactOp lift2 gaussOp indicial at *
  push_cast
  field_simp [H]
  linear_combination (base h x)*F*hh

#print axioms chart_jets
#print axioms actual_compact
#print axioms indicial_BF
#print axioms lift_jets
#print axioms actual_gauss_factor
end AdS5CFT4.Gauge.RNChargedThermalIR
