import AdS5CFT4.Gauge.GlobalDiracFrame
/-! Biaxially squashed S3 radial Lorentzian frame. Unit sphere
quaternion connection/bracket from the independently checked geometry
is reused, but the unequal fiber radius is explicit.
Indices 0=t,1,2=horizontal,3=Hopf,4=proper radial.
Frame-bracket coefficients u=2b/a² and v=2/b, where a,b scale the
unit-round frame. All Levi-Civita and Ricci contractions below use
actual Koszul plus the noncoordinate bracket term. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real Matrix Finset
open scoped BigOperators
abbrev Ix:=Fin 5
def η(i:Ix):ℝ:=if i=0 then -1 else 1
def aScale(a b:ℝ)(i:Fin 3):ℝ:=if i=2 then b else a
def angularBr(u v:ℝ)(a b c:Ix):ℝ:=
  (if a=1∧b=2∧c=3 then u else 0)+(if a=2∧b=1∧c=3 then -u else 0)+
  (if (a=2∧b=3∧c=1)∨(a=3∧b=1∧c=2) then v else 0)+
  (if (a=3∧b=2∧c=1)∨(a=1∧b=3∧c=2) then -v else 0)
theorem actual_scaled_sphere_coeffs {a b:ℝ}(ap:0<a)(bp:0<b)(i j k:Fin 3):
    angularBr (2*b/a^2) (2/b) (GlobalDirac.angularIndex i)
      (GlobalDirac.angularIndex j) (GlobalDirac.angularIndex k)=
    GlobalDirac.bracket (GlobalDirac.angularIndex k) (GlobalDirac.angularIndex i) (GlobalDirac.angularIndex j)*
      aScale a b k/(aScale a b i*aScale a b j):=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>
    norm_num [angularBr,GlobalDirac.angularIndex,GlobalDirac.bracket,GlobalDirac.ae,aScale] <;>
    field_simp [ap.ne',bp.ne'] <;>ring
/- The constant scale factors on each S³ slice follow the actual
quaternion vector fields; their regular differentiability is the
ordinary bilinear quaternion map already checked in the round frame. -/
theorem genuine_scaled_bracket {a b:ℝ}(ap:0<a)(bp:0<b)
    {x:AdS4CFT3.OneLoop.Frame.H}(hx:‖x‖=1)(i j:Fin 3)
    (D:∀k:Fin 3,DifferentiableAt ℝ (AdS4CFT3.OneLoop.Frame.frame k) x):
    VectorField.lieBracket ℝ ((aScale a b i)⁻¹ • AdS4CFT3.OneLoop.Frame.frame i)
      ((aScale a b j)⁻¹ • AdS4CFT3.OneLoop.Frame.frame j) x =
    ∑k:Fin 3,angularBr (2*b/a^2) (2/b) (GlobalDirac.angularIndex i) (GlobalDirac.angularIndex j)
      (GlobalDirac.angularIndex k) • ((aScale a b k)⁻¹ • AdS4CFT3.OneLoop.Frame.frame k x):=by
  rw [VectorField.lieBracket_const_smul_left (D i),VectorField.lieBracket_const_smul_right (D j),
      GlobalDirac.actual_sphere_bracket hx,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [actual_scaled_sphere_coeffs ap bp]
  simp only [smul_smul]
  congr 1
  have A(i:Fin 3):aScale a b i≠0:=by unfold aScale;split_ifs <;>positivity
  field_simp [A i,A j,A k] <;>ring
def br(q:Ix→ℝ)(u v:ℝ)(a b c:Ix):ℝ:=
  (if a=4∧b≠4∧b=c then -q b else 0)+(if b=4∧a≠4∧a=c then q a else 0)+angularBr u v a b c
def Γ(q:Ix→ℝ)(u v:ℝ)(a b c:Ix):ℝ:=
  η c*(η c*br q u v a b c-η a*br q u v b c a+η b*br q u v c a b)/2
def curv(q dq:Ix→ℝ)(u v du dv:ℝ)(a b c d:Ix):ℝ:=
  (if a=4 then Γ dq du dv b c d else 0)-(if b=4 then Γ dq du dv a c d else 0)+
  ∑m:Ix,(Γ q u v b c m*Γ q u v a m d-Γ q u v a c m*Γ q u v b m d-
          br q u v a b m*Γ q u v m c d)
def ric(q dq:Ix→ℝ)(u v du dv:ℝ)(a b:Ix):ℝ:=∑c:Ix,curv q dq u v du dv c a b c
def qsum(q:Ix→ℝ):ℝ:=q 0+q 1+q 2+q 3
def diagRic(q dq:Ix→ℝ)(u v:ℝ)(a:Ix):ℝ:=
    if a=4 then -(dq 0+q 0^2+dq 1+q 1^2+dq 2+q 2^2+dq 3+q 3^2) else
    if a=0 then dq 0+q 0*qsum q else
    if a=3 then u^2/2-dq 3-q 3*qsum q else
    u*v-u^2/2-dq a-q a*qsum q
def Γfast(q:Ix→ℝ)(u v:ℝ)(a b c:Ix):ℝ:=
    (if a≠4∧b=4∧a=c then q a else 0)+(if a≠4∧a=b∧c=4 then -η a*q a else 0)+
    (if (a=1∧b=2∧c=3)∨(a=2∧b=3∧c=1) then u/2 else 0)+
    (if (a=2∧b=1∧c=3)∨(a=1∧b=3∧c=2) then -u/2 else 0)+
    (if a=3∧b=1∧c=2 then v-u/2 else 0)+(if a=3∧b=2∧c=1 then -(v-u/2) else 0)
set_option maxHeartbeats 800000 in
theorem actual_sparse_Γ(q:Ix→ℝ)(u v:ℝ)(a b c:Ix):
    Γ q u v a b c=Γfast q u v a b c:=by
  fin_cases a <;>fin_cases b <;>fin_cases c <;>norm_num [Γ,Γfast,br,angularBr,η] <;>ring
#print axioms genuine_scaled_bracket
#print axioms actual_sparse_Γ
end AdS5CFT4.Gauge.Eguchi
