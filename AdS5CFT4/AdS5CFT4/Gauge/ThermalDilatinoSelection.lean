import AdS5CFT4.Gauge.ThermalDilatinoUV
/-! The chosen regular branch is not a fitted UV ratio. In the two
actual radial eigenspaces the coefficient of the singular spin-frame
projector must vanish at the horizon. This algebraic necessary
condition selects the relative spinor uniquely. The existence of
finite regular ingoing frame for this selected pair was shown
independently, not assumed in the selection. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (gamma)

theorem hor_projector_zero {w:Spin→ℂ}(hw:gamma 0*ᵥw=w):
    bp*ᵥ(w+timeFlip w)=0:=by
  obtain ⟨A,C⟩:=B_w hw
  unfold bp
  simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.mulVec_add,Matrix.one_mulVec,A,C]
  module

theorem relative_horizon_selection {w u:Spin→ℂ}
    (hw:gamma 0*ᵥw=w)(hu:gamma 0*ᵥu= -u)
    (hzero:bp*ᵥ(w+u)=0):
    u=timeFlip w:=by
  have A: B*ᵥw= -timeFlip w:=(B_w hw).1
  have C:B*ᵥu=timeFlip u:=by
    unfold B timeFlip
    rw [RNDirac.gamma_anti (by decide:(0:RNDirac.Ix)≠4),Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hu,Matrix.mulVec_neg,neg_neg]
  have E:(w+u)+(-timeFlip w+timeFlip u)=0:=by
    unfold bp at hzero
    simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.mulVec_add,Matrix.one_mulVec,A,C] at hzero
    have Q:(1/2:ℂ) • ((w+u)+(-timeFlip w+timeFlip u))=0:=by
      calc _=(1/2:ℂ) • (w+ -timeFlip w)+(1/2:ℂ) • (u+timeFlip u):=by module
           _=0:=hzero
    exact (smul_eq_zero.mp Q).resolve_left (by norm_num)
  have F:gamma 0*ᵥ((w+u)+(-timeFlip w+timeFlip u))=0:=by rw [E,Matrix.mulVec_zero]
  have U:gamma 0*ᵥtimeFlip u=timeFlip u:=by
    unfold timeFlip;rw [Matrix.mulVec_mulVec];exact C
  simp only [Matrix.mulVec_add,Matrix.mulVec_neg,hw,hu,radial_flip hw,U,Matrix.mulVec_zero] at F
  have F':(w-u)+(timeFlip w+timeFlip u)=0:=by simpa [sub_eq_add_neg] using F
  have G:(2:ℂ) • (u-timeFlip w)=0:=by
    calc (2:ℂ) • (u-timeFlip w)=((w+u)+(-timeFlip w+timeFlip u))-((w-u)+(timeFlip w+timeFlip u)):=by module
         _=0:=by rw [E,F',sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp G).resolve_left (by norm_num))
#print axioms hor_projector_zero
#print axioms relative_horizon_selection
end AdS5CFT4.Gauge.ThermalDilatino
