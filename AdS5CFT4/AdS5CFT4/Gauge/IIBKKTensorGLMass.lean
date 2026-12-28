import AdS5CFT4.Gauge.IIBKKTensorRR
/-! Selected external TT tensor mode with a sphere harmonic: the
actual linearized ten-dimensional Einstein condition is equivalent
to the massive external Ricci operator. The harmonic eigenvalue is
an independent sphere Laplacian input, not inferred from the desired
external mass. Nonzero Y at a point suffices to divide the product
mode. No claim of a global normalizable GL eigenfunction or
instability threshold. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Matrix Real Filter
open scoped Topology BigOperators
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

def linearizedEinstein(g s:M)(E S:DDMat I)(P:ModeJet)(L:ℝ):Prop:=
  ∀i j:J,modeRicci g s E S P i j=rrMode P L i j
def massiveExternal(g:M)(E:DDMat I)(P:ModeJet)(L m2:ℝ):Prop:=
  ∀i j:I,linearRicci g P.H E P.F i j+4/L^2*P.H i j+m2*P.H i j/2=0

theorem actual_massive_equivalence {g s:M}(hg:g.det≠0)(hs:s.det≠0)
    (E S:DDMat I)(P:ModeJet)(tt:TTJet g P)(L m2:ℝ)
    (harmonic:angularLaplacian s P= -m2*P.Y)(yn:P.Y≠0):
    linearizedEinstein g s E S P L ↔ massiveExternal g E P L m2:=by
  obtain ⟨A,B,C,D⟩:=actual_TT_product_rows hg hs E S P tt
  unfold linearizedEinstein massiveExternal
  constructor
  · intro h i j
    have Q:=h (.inl i) (.inl j)
    rw [A,harmonic] at Q
    change P.Y*linearRicci g P.H E P.F i j-(-m2*P.Y)*P.H i j/2=
      (-(4/L^2))*(P.Y*P.H i j) at Q
    have K:P.Y*(linearRicci g P.H E P.F i j+4/L^2*P.H i j+m2*P.H i j/2)=0:=by
      linear_combination Q
    exact (mul_eq_zero.mp K).resolve_left yn
  · intro h i j
    cases i with
    | inl i=>cases j with
      | inl j=>
        rw [A,harmonic]
        change P.Y*linearRicci g P.H E P.F i j-(-m2*P.Y)*P.H i j/2=
          (-(4/L^2))*(P.Y*P.H i j)
        linear_combination P.Y*(h i j)
      | inr j=>rw [C];rfl
    | inr i=>cases j with
      | inl j=>rw [D];rfl
      | inr j=>rw [B];rfl

def actualEinsteinResidual(g s H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)(L t:ℝ)(i j:J):ℝ:=
  coordinateRicci (perturb (baseProduct g s) (modeProduct H Y) t) x i j-
    coordinateRR (g (leftCoord x)+t•(Y (rightCoord x)•H (leftCoord x))) (s (rightCoord x)) L i j

theorem actual_residual_jet(g s H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
    (hg:(g (leftCoord x)).det≠0)(hs:(s (rightCoord x)).det≠0)
    (normalG:metricPart g (leftCoord x)=0)(normalS:metricPart s (rightCoord x)=0)
    (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
    (base1:Smooth1 (baseProduct g s))(base2:Smooth2 (baseProduct g s))
    (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))(L:ℝ)(i j:J):
    HasDerivAt (fun t=>actualEinsteinResidual g s H Y x L t i j)
      (modeRicci (g (leftCoord x)) (s (rightCoord x)) (metricSecond g (leftCoord x))
        (metricSecond s (rightCoord x)) (fieldJet H Y x) i j-rrMode (fieldJet H Y x) L i j) 0:=by
  exact (actual_modeRicci g s H Y x hg hs normalG normalS hH hY hH2 hY2 base1 base2 mode1 mode2 i j).fun_sub
    (actual_RR_variation (g (leftCoord x)) (s (rightCoord x)) (fieldJet H Y x) L i j)

theorem actual_IIB_linearized_mass(g s H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
    (hg:(g (leftCoord x)).det≠0)(hs:(s (rightCoord x)).det≠0)
    (normalG:metricPart g (leftCoord x)=0)(normalS:metricPart s (rightCoord x)=0)
    (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
    (base1:Smooth1 (baseProduct g s))(base2:Smooth2 (baseProduct g s))
    (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))
    (tt:TTJet (g (leftCoord x)) (fieldJet H Y x))(L m2:ℝ)
    (harmonic:angularLaplacian (s (rightCoord x)) (fieldJet H Y x)= -m2*(fieldJet H Y x).Y)
    (yn:(fieldJet H Y x).Y≠0):
    (∀i j:J,deriv (fun t=>actualEinsteinResidual g s H Y x L t i j) 0=0) ↔
    massiveExternal (g (leftCoord x)) (metricSecond g (leftCoord x)) (fieldJet H Y x) L m2:=by
  have E(i j:J):deriv (fun t=>actualEinsteinResidual g s H Y x L t i j) 0=
      modeRicci (g (leftCoord x)) (s (rightCoord x)) (metricSecond g (leftCoord x))
        (metricSecond s (rightCoord x)) (fieldJet H Y x) i j-rrMode (fieldJet H Y x) L i j:=
    (actual_residual_jet g s H Y x hg hs normalG normalS hH hY hH2 hY2 base1 base2 mode1 mode2 L i j).deriv
  simp_rw [E,sub_eq_zero]
  exact actual_massive_equivalence hg hs (metricSecond g (leftCoord x)) (metricSecond s (rightCoord x))
    (fieldJet H Y x) tt L m2 harmonic yn

#print axioms actual_massive_equivalence
#print axioms actual_IIB_linearized_mass
end AdS5CFT4.Gauge.IIBLinear.GL
