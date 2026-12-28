import AdS5CFT4.Gauge.RCurrentJJJKinematics
/-! Actual complexified SO(6) Fourier amplitudes for the AdS5 cubic
vertex. Boundary momenta and polarizations are arbitrary real
four-vectors. The radial-amplitude/derivative symbols will be bound
to the independently checked actual Maxwell profiles. The pure
gauge leg is d(λ e^{ir·x}) with radial-constant gauge parameter. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix
open scoped BigOperators
abbrev Ix:=Fin 5
def transAmp(e:Vec)(u:ℝ)(X:MatC)(i:Ix):MatC:=
  Fin.cases 0 (fun ν=>((u*e ν:ℝ):ℂ)•X) i
def transPart(p e:Vec)(u d:ℝ)(X:MatC)(i j:Ix):MatC:=
  Fin.cases (Fin.cases 0 (fun ν=>((d*e ν:ℝ):ℂ)•X) j)
    (fun μ=>Fin.cases 0 (fun ν=>(((p μ*u*e ν:ℝ):ℂ)*Complex.I)•X) j) i
def gaugeAmp(r:Vec)(Z:MatC)(i:Ix):MatC:=
  Fin.cases 0 (fun μ=>((r μ:ℂ)*Complex.I)•Z) i
def gaugePart(r:Vec)(Z:MatC)(i j:Ix):MatC:=
  Fin.cases 0 (fun μ=>Fin.cases 0 (fun ν=>((-r μ*r ν:ℝ):ℂ)•Z) j) i
def linearCurl(P:Ix→Ix→MatC)(i j:Ix):MatC:=P i j-P j i
def cross(A B:Ix→MatC)(i j:Ix):MatC:=bracket (A i) (B j)+bracket (B i) (A j)
def curvature(A:Ix→MatC)(P:Ix→Ix→MatC)(i j:Ix):MatC:=
  linearCurl P i j+bracket (A i) (A j)

theorem bracket_smul(a b:ℂ)(X Y:MatC):bracket (a•X) (b•Y)=(a*b)•bracket X Y:=by
  unfold bracket
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
  rw [mul_comm b a]
theorem bracket_addL(X Y Z:MatC):bracket (X+Y) Z=bracket X Z+bracket Y Z:=by
  unfold bracket
  simp only [Matrix.add_mul,Matrix.mul_add]
  abel
theorem bracket_addR(X Y Z:MatC):bracket X (Y+Z)=bracket X Y+bracket X Z:=by
  unfold bracket
  simp only [Matrix.add_mul,Matrix.mul_add]
  abel
theorem bracket_flip(X Y:MatC):bracket Y X= -bracket X Y:=by unfold bracket;abel
theorem bracket_same(X:MatC):bracket X X=0:=by simp [bracket]
theorem bracket_zeroL(X:MatC):bracket 0 X=0:=by simp [bracket]
theorem bracket_zeroR(X:MatC):bracket X 0=0:=by simp [bracket]

theorem pure_gauge_curl(r:Vec)(Z:MatC)(i j:Ix):linearCurl (gaugePart r Z) i j=0:=by
  unfold linearCurl
  refine Fin.cases ?_ (fun μ=>?_) i
  · refine Fin.cases ?_ (fun ν=>?_) j <;> simp [gaugePart]
  · refine Fin.cases ?_ (fun ν=>?_) j
    · simp [gaugePart]
    · have E: -r μ*r ν= -r ν*r μ:=by ring
      simp [gaugePart,mul_comm]
theorem trans_same_color(e:Vec)(u:ℝ)(X:MatC)(i j:Ix):bracket (transAmp e u X i) (transAmp e u X j)=0:=by
  refine Fin.cases ?_ (fun μ=>?_) i
  · refine Fin.cases ?_ (fun ν=>?_) j <;> simp [transAmp,bracket_zeroL]
  · refine Fin.cases ?_ (fun ν=>?_) j
    · simp [transAmp,bracket_zeroR]
    · simp [transAmp,bracket_smul,bracket_same]
theorem gauge_same_color(r:Vec)(Z:MatC)(i j:Ix):bracket (gaugeAmp r Z i) (gaugeAmp r Z j)=0:=by
  refine Fin.cases ?_ (fun μ=>?_) i
  · refine Fin.cases ?_ (fun ν=>?_) j <;> simp [gaugeAmp,bracket_zeroL]
  · refine Fin.cases ?_ (fun ν=>?_) j
    · simp [gaugeAmp,bracket_zeroR]
    · simp [gaugeAmp,bracket_smul,bracket_same]

theorem actual_spatial_linearCurl(p e:Vec)(u d:ℝ)(X:MatC)(i j:Fin 4):
    linearCurl (transPart p e u d X) i.succ j.succ=
      (((u*wedge p e i j:ℝ):ℂ)*Complex.I)•X:=by
  change (((p i*u*e j:ℝ):ℂ)*Complex.I)•X -
    (((p j*u*e i:ℝ):ℂ)*Complex.I)•X=_
  rw [←sub_smul]
  apply congrArg (fun c:ℂ=>c•X)
  unfold wedge
  push_cast
  ring
theorem actual_spatial_cross(r e:Vec)(u:ℝ)(Z X:MatC)(i j:Fin 4):
    cross (gaugeAmp r Z) (transAmp e u X) i.succ j.succ=
      (((u*wedge r e i j:ℝ):ℂ)*Complex.I)•bracket Z X:=by
  change bracket (((r i:ℂ)*Complex.I)•Z) (((u*e j:ℝ):ℂ)•X)+
    bracket (((u*e i:ℝ):ℂ)•X) (((r j:ℂ)*Complex.I)•Z)=_
  rw [bracket_smul,bracket_smul,bracket_flip Z X,smul_neg,←sub_eq_add_neg,←sub_smul]
  apply congrArg (fun c:ℂ=>c•bracket Z X)
  unfold wedge
  push_cast
  ring
theorem cross_radial_left(r e:Vec)(u:ℝ)(Z X:MatC)(i:Ix):
    cross (gaugeAmp r Z) (transAmp e u X) 0 i=0:=by
  unfold cross
  simp [gaugeAmp,transAmp,bracket_zeroL]
theorem cross_radial_right(r e:Vec)(u:ℝ)(Z X:MatC)(i:Ix):
    cross (gaugeAmp r Z) (transAmp e u X) i 0=0:=by
  unfold cross
  simp [gaugeAmp,transAmp,bracket_zeroR]

def combine(A B C:Ix→MatC)(s t u:ℂ)(i:Ix):MatC:=s•A i+t•B i+u•C i
def combinePart(A B C:Ix→Ix→MatC)(s t u:ℂ)(i j:Ix):MatC:=
  s•A i j+t•B i j+u•C i j
theorem actual_three_source_curvature(A B C:Ix→MatC)(DA DB DC:Ix→Ix→MatC)
    (i j:Ix)(hA:linearCurl DA i j=0)
    (aa:bracket (A i) (A j)=0)(bb:bracket (B i) (B j)=0)(cc:bracket (C i) (C j)=0)
    (s t u:ℂ):
    curvature (combine A B C s t u) (combinePart DA DB DC s t u) i j=
      polyCurvature (linearCurl DB i j) (linearCurl DC i j)
        (cross A B i j) (cross A C i j) (cross B C i j) s t u:=by
  have P:linearCurl (combinePart DA DB DC s t u) i j=
      t•linearCurl DB i j+u•linearCurl DC i j:=by
    have E:DA i j=DA j i:=sub_eq_zero.mp hA
    unfold linearCurl combinePart
    rw [E]
    simp only [smul_sub]
    abel
  unfold curvature combine polyCurvature cross
  rw [P]
  simp only [bracket_addL,bracket_addR,bracket_smul,aa,bb,cc,smul_zero,zero_add,add_zero,smul_add]
  module

/-- True original local curvature-squared coefficient evaluated on a
gradient source and two equally normalized matrix plane waves. -/
theorem actual_Fourier_cubic(p e q f:Vec)(v vd w wd:ℝ)(Z X Y:MatC)(i j:Ix):
    mixedEight (fun s t u=>euclideanYM
      (curvature (combine (gaugeAmp (incoming p q) Z) (transAmp e v X) (transAmp f w Y) s t u)
        (combinePart (gaugePart (incoming p q) Z) (transPart p e v vd X) (transPart q f w wd Y) s t u) i j))=
    -((linearCurl (transPart p e v vd X) i j*cross (gaugeAmp (incoming p q) Z) (transAmp f w Y) i j).trace+
      (linearCurl (transPart q f w wd Y) i j*cross (gaugeAmp (incoming p q) Z) (transAmp e v X) i j).trace)/4:=by
  have E(s t u:ℂ):curvature (combine (gaugeAmp (incoming p q) Z) (transAmp e v X) (transAmp f w Y) s t u)
      (combinePart (gaugePart (incoming p q) Z) (transPart p e v vd X) (transPart q f w wd Y) s t u) i j=
      polyCurvature (linearCurl (transPart p e v vd X) i j) (linearCurl (transPart q f w wd Y) i j)
        (cross (gaugeAmp (incoming p q) Z) (transAmp e v X) i j)
        (cross (gaugeAmp (incoming p q) Z) (transAmp f w Y) i j)
        (cross (transAmp e v X) (transAmp f w Y) i j) s t u:=
    actual_three_source_curvature _ _ _ _ _ _ i j (pure_gauge_curl _ _ _ _)
      (gauge_same_color _ _ _ _) (trans_same_color _ _ _ _ _) (trans_same_color _ _ _ _ _) s t u
  simp_rw [E]
  exact actual_YM_cubic _ _ _ _ _
#print axioms pure_gauge_curl
#print axioms actual_spatial_cross
#print axioms actual_Fourier_cubic
end AdS5CFT4.Gauge.RCurrentJJJ
