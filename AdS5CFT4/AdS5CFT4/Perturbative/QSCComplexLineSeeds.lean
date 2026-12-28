import AdS5CFT4.Perturbative.QSCComplexLaurentLine
import AdS5CFT4.Perturbative.QSCParameterMatrixFamily

/-! Bind the true physical Konishi leading charge
matrix to the polynomial-parameter seed construction.
The same actual finite seed can be restricted to
every compact complex parameter disk, not independently
refitted at each complex parameter. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Metric
set_option backward.isDefEq.respectTransparency false

theorem LaurentLine.rLeading(T:LaurentLine)(u:ℂ):T.r u 0=chiAction (kinInputA T.d):=by
  unfold LaurentLine.r
  rw [T.pLeading]

theorem LaurentLine.polyCols(T:LaurentLine)(n:ℕ)(i:Fin 4):
    Nonempty (PolySeedFamily T.p T.r kinM (kinH T.d i) ((kinLeading (kinInputA T.d) T.d).col i) (n+1)):=by
  let A:=kinInputA T.d
  let R:=chiAction A
  have P:∀a,A a*R a=kinProducts T.d a:=kinInputA_products T.d
  have D:det (kinLeading A T.d)≠0:=kin_leading_det A R T.d T.dLow T.dHigh P
  have L:=kin_leading_matrix A R T.d T.dLow T.dHigh P
  exact polySeed_family_exists T.p T.r kinM A R (kinH T.d i) ((kinLeading A T.d).col i)
    T.pEven T.rEven T.pPoly T.rPoly T.pLeading T.rLeading
    (kin_col_homogeneous A R T.d T.dLow T.dHigh P i)
    (fun k K=>coeffOperator_det kinM (kinH T.d) A R (kinLeading A T.d) D L _
      (kinH_even_nonresonant T.d T.dLow T.dHigh k K i)) n

def ComplexLineSeeds(T:LaurentLine)(k:ℕ):Type:=
  ∀i:Fin 4,PolySeedFamily T.p T.r kinM (kinH T.d i) ((kinLeading (kinInputA T.d) T.d).col i) k

def LaurentLine.complexSeeds(T:LaurentLine)(n:ℕ):ComplexLineSeeds T (n+1):=
  fun i=>Classical.choice (T.polyCols n i)

def ColumnSeed.retarget {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v v':Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(V:v=v'):ColumnSeed p r m h v' k where
  B:=S.B
  analytic:=S.analytic
  atZero:=S.atZero.trans V
  rem:=S.rem
  regular:=S.regular
  factor:=S.factor

def ComplexLineSeeds.at {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)(u:ℂ):KinMatrixSeed (T.p u) (T.r u) T.d k:=
  ⟨fun i=>(S i).seed u |>.retarget (by rw [T.pLeading])⟩

theorem ComplexLineSeeds.matrix_entry {T:LaurentLine}{k:ℕ}(S:ComplexLineSeeds T k)(u w:ℂ)(a i:Fin 4):
    (S.at u).matrix w a i=((S i).seed u).B w a:=rfl

#print axioms LaurentLine.polyCols
#print axioms ComplexLineSeeds.matrix_entry
end AdS5CFT4.Perturbative.QSC.MixedQ
