import AdS5CFT4.Gauge.IIBLinearTTCommute
import AdS5CFT4.Gauge.IIBLinearCovariantHessian
import AdS5CFT4.Gauge.IIBKKTensorGLMass
/-! Exact KK tensor threshold operator in a general Einstein
background. Lichnerowicz here denotes the Einstein-shifted
operator −∇²−2Riem on symmetric TT tensors (ordinary mathematical
Lichnerowicz Laplacian also contains the two Ricci rotations).
Its eigenvalue −m² is dictated by the genuine sphere Laplacian.
The sign is not inferred from a known numerical GL threshold. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def shiftedLichnerowicz(G H:Mat ι)(E F:DDMat ι)(i j:ι):ℝ:=
  -roughLaplacian G (normalHessian G H E F) i j-2*curvatureTidal G H E i j

structure TTSecond(G H:Mat ι)(E F:DDMat ι):Prop where
  metricSymm:G.IsSymm
  tensorSymm:H.IsSymm
  metricJetSymm:∀a b i j,E a b i j=E a b j i
  metricMixed:∀a b i j,E a b i j=E b a i j
  tensorJetSymm:∀a b i j,F a b i j=F a b j i
  tensorMixed:∀a b i j,F a b i j=F b a i j
  traceSecond:∀a b,traceHessian G (normalHessian G H E F) a b=0
  divergenceSecond:∀a j,divDerivative G (normalHessian G H E F) a j=0

theorem TT_Ricci_lichnerowicz(G H:Mat ι)(E F:DDMat ι)(gn:G.det≠0)
    (tt:TTSecond G H E F)(lam:ℝ)(ein:∀i j,ricciJet G 0 E i j=lam*G i j)(i j:ι):
    linearRicci G H E F i j=shiftedLichnerowicz G H E F i j/2+lam*H i j:=by
  have hi:(G⁻¹).IsSymm:=by rw [Matrix.IsSymm,Matrix.transpose_nonsing_inv,tt.metricSymm]
  have I:∀p q,G⁻¹ p q=G⁻¹ q p:=fun p q=>(congrArg (fun A:Mat ι=>A q p) hi)
  have Hs:∀p q,H p q=H q p:=fun p q=>(congrArg (fun A:Mat ι=>A q p) tt.tensorSymm)
  rw [TT_four_terms G H E F I tt.metricJetSymm Hs tt.tensorJetSymm tt.traceSecond]
  rw [commute_TT_divergence G H E F I tt.metricJetSymm tt.metricMixed tt.tensorMixed tt.divergenceSecond i j,
      commute_TT_divergence G H E F I tt.metricJetSymm tt.metricMixed tt.tensorMixed tt.divergenceSecond j i,
      rotate_Einstein G H E gn lam ein i j,rotate_Einstein G H E gn lam ein j i,
      curvatureTidal_sym G H E tt.metricSymm tt.tensorSymm tt.metricJetSymm tt.metricMixed j i,Hs j i]
  unfold shiftedLichnerowicz
  ring

open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM)

theorem true_GL_threshold_equivalence {g s:M}(hg:g.det≠0)(hs:s.det≠0)
    (E S:DDMat I)(P:ModeJet)(tt:TTJet g P)(tt2:TTSecond g P.H E P.F)
    (L m2:ℝ)(ein:∀i j,ricciJet g 0 E i j= -(4/L^2)*g i j)
    (harmonic:angularLaplacian s P= -m2*P.Y)(yn:P.Y≠0):
    linearizedEinstein g s E S P L ↔
      ∀i j:I,shiftedLichnerowicz g P.H E P.F i j= -m2*P.H i j:=by
  rw [actual_massive_equivalence hg hs E S P tt L m2 harmonic yn]
  unfold massiveExternal
  simp_rw [TT_Ricci_lichnerowicz g P.H E P.F hg tt2 (-(4/L^2)) ein]
  constructor
  · intro h i j;linear_combination 2*(h i j)
  · intro h i j;linear_combination (h i j)/2

#print axioms TT_Ricci_lichnerowicz
#print axioms true_GL_threshold_equivalence
end AdS5CFT4.Gauge.IIBLinear
