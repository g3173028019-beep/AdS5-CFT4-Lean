import AdS5CFT4.Perturbative.QSCParameterUpperTransport
import AdS5CFT4.Perturbative.QSCKonishiGlobalMixed

/-! The physical mixed Q construction is genuinely
continuous as a family. Every individual member is the
same original QQ solution with its charge normalization;
all are constructed simultaneously, rather than choosing
unrelated possible Q functions at separate parameters. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure ParameterUpperData(X:KinParameterData E) where
  P:E  →  ℂ  →  Vec4
  R:E  →  ℂ  →  Vec4
  PC:ContinuousOn (fun q:E × ℂ => P q.1 q.2) (paramUpper E)
  RC:ContinuousOn (fun q:E × ℂ => R q.1 q.2) (paramUpper E)
  PDiff:∀x,UpperDiff (P x)
  RDiff:∀x,UpperDiff (R x)
  nullReduced:∀x w,X.r x w⬝ᵥX.p x w=0
  nullUpper:∀x z,0<z.im → R x z⬝ᵥP x z=0
  height:ℝ
  chartP:∀x z,Above height z → P x z=physicalPChart (X.p x) z
  chartR:∀x z,Above height z → R x z=physicalRChart (X.r x) z

def ParameterUpperData.at {X:KinParameterData E}(A:ParameterUpperData X)(x:E):KonishiUpperData (X.dim x):=
  ⟨X.p x,X.r x,X.pEven x,X.rEven x,A.nullReduced x,X.products x,A.P x,A.R x,
    A.PDiff x,A.RDiff x,A.nullUpper x,A.height,A.chartP x,A.chartR x⟩

structure FamilyMixedSolution {X:KinParameterData E}(A:ParameterUpperData X) where
  sol:∀x:E,KonishiMixedSolution (A.at x)
  continuous:ContinuousOn (fun q:E × ℂ => (sol q.1).Q q.2) (paramUpper E)

theorem parameter_mixed_exists {X:KinParameterData E}(A:ParameterUpperData X):
    Nonempty (FamilyMixedSolution A):=by
  obtain ⟨S⟩:=family_matrix_seed X 15
  obtain ⟨B⟩:=family_seed_uniform_bounds S
  let H:=max A.height (max 1 B.radius⁻¹)
  have high(x:E)(z:ℂ)(Z:Above H z):High (B.allBounds x).radius z:=by
    rw [B.radiusEq]
    exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt Z,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt Z⟩
  have asym(z:ℂ)(Z:Above H z):Above A.height z:=(le_max_left _ _).trans_lt Z
  have half(z:ℂ)(Z:Above H z):Above H (z+I/2):=by
    unfold Above at *
    simp [Complex.add_im,Complex.div_im]
    linarith
  have F(x:E)(z:ℂ)(Z:Above H z):(S.at x).highQ z=zTransfer (A.P x) (A.R x) z*(S.at x).highQ (z+I):=by
    rw [zTransfer,A.chartP _ _ (asym _ (half _ Z)),A.chartR _ _ (asym _ (half _ Z))]
    exact high_actual_transport _ (B.allBounds x) (X.dimLow x) (X.dimHigh x) (A.nullReduced x) z (high _ _ Z)
  let Q:E  →  ℂ  →  Mat4:=fun x => extendUpper (A.P x) (A.R x) (S.at x).highQ H
  have holo(x:E)(z:ℂ)(Z:0<z.im):MatrixDiffAt (Q x) z:=
    extend_upper_holomorphic _ _ _ H (A.PDiff x) (A.RDiff x) (F x)
      (fun w W => high_actual_holomorphic _ (B.allBounds x) (X.dimLow x) (X.dimHigh x) (A.nullReduced x) w (high _ _ W)) z Z
  have detQ(x:E)(z:ℂ)(Z:0<z.im):det (Q x z)=det (kinLeading (X.p x 0) (X.dim x)):=
    extend_determinant _ _ _ H _ (A.nullUpper x)
      (fun w W => high_actual_determinant _ (B.allBounds x) (X.dimLow x) (X.dimHigh x) (A.nullReduced x) w (high _ _ W)) z Z
  have transfer(x:E)(u:ℂ)(U0:1/2<u.im):lower (Q x) u=U (A.P x u) (A.R x u)*upper (Q x) u:=by
    have J:=extend_actual_transport (A.P x) (A.R x) (S.at x).highQ H (F x) (u-I/2)
    change Q x (u-I/2)=zTransfer (A.P x) (A.R x) (u-I/2)*Q x (u-I/2+I) at J
    unfold zTransfer at J
    rw [show u-I/2+I/2=u by ring,show u-I/2+I=u+I/2 by ring] at J
    exact J
  have leading(x:E)(z:ℂ)(Z:Above H z):
      Tendsto (fun n:ℕ => powerNormalized kinM (kinH (X.dim x)) (Q x (rising z n)) (rising z n))
        atTop (𝓝 (kinLeading (X.p x 0) (X.dim x))):=by
    apply (high_actual_leading _ (B.allBounds x) (X.dimLow x) (X.dimHigh x) (A.nullReduced x) z (high _ _ Z)).congr
    intro n
    rw [show Q x (rising z n)=(S.at x).highQ (rising z n) from
      extend_agrees_high _ _ _ H (F x) _ (above_rising H z Z n)]
  have QC:ContinuousOn (fun q:E × ℂ => (S.at q.1).highQ q.2) (Set.univ ×ˢ {z:ℂ|Above H z}):=
    (param_highQ_cont S B A.nullReduced).mono (fun q Q0 => ⟨Q0.1,by
      rw [←B.radiusEq q.1]
      exact high q.1 q.2 Q0.2⟩)
  let sol(x:E):KonishiMixedSolution (A.at x):=⟨Q x,holo x,transfer x,detQ x,H,leading x⟩
  have C:ContinuousOn (fun q:E × ℂ => Q q.1 q.2) (paramUpper E):=
    param_extend_cont A.P A.R (fun x => (S.at x).highQ) H A.PC A.RC QC F
  exact ⟨⟨sol,C⟩⟩

#print axioms parameter_mixed_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
