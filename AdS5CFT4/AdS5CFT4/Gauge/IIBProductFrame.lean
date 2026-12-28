import AdS5CFT4.Gauge.IIBProductFrameSplit
/-! Actual coordinate product five-form evaluated on oriented frame
vectors, with the complete closedness from Moduli's general
differentiable product top-form lemma. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

def actualF5(A B:Patch)(f:ℝ):XX→XX [⋀^Fin 5]→L[ℝ] ℝ:=RR.localF5 f (volume A) (volume B)

theorem actual_F5_closed(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (dA:∀i j,DifferentiableAt ℝ (fun y=>A.g y i j) x.1)
    (dB:∀i j,DifferentiableAt ℝ (fun y=>B.g y i j) x.2)(f:ℝ):
    extDeriv (actualF5 A B f) x=0:=
  RR.RR_bianchi f (volume_differentiable A x.1 ha dA) (volume_differentiable B x.2 hb dB)

def leftVec(E:M)(i:I):XX:=(column E i,0)
def rightVec(F:M)(i:I):XX:=(0,column F i)

theorem actual_F5_on_left(A B:Patch)(x:XX)(E:OrientedFrame (A.g x.1) flat5)(f:ℝ):
    actualF5 A B f x (leftVec E.E)= -f:=by
  have D:|Matrix.det (Matrix.of flat5)|=1:=by rw [flat5_det];norm_num
  have H:=frame_volume E D
  have H0:volume A x.1*E.E.det=1:=H
  have L:RR.sector RR.bulkProj (volume A) x (leftVec E.E)=1:=by
    change volume A x.1*RR.volCoord (column E.E)=1
    rwa [actual_coord_volume_cols]
  have R:RR.sector RR.angularProj (volume B) x (leftVec E.E)=0:=by
    change volume B x.2*RR.volCoord (fun _:I=>0)=0
    rw [RR.volCoord.map_coord_zero (0:I) rfl,mul_zero]
  unfold actualF5 RR.localF5
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul,L,R]
  ring

theorem actual_F5_on_right(A B:Patch)(x:XX)(F:OrientedFrame (B.g x.2) 1)(f:ℝ):
    actualF5 A B f x (rightVec F.E)=f:=by
  have H:=frame_volume F (by simp)
  have H0:volume B x.2*F.E.det=1:=H
  have R:RR.sector RR.angularProj (volume B) x (rightVec F.E)=1:=by
    change volume B x.2*RR.volCoord (column F.E)=1
    rwa [actual_coord_volume_cols]
  have L:RR.sector RR.bulkProj (volume A) x (rightVec F.E)=0:=by
    change volume A x.1*RR.volCoord (fun _:I=>0)=0
    rw [RR.volCoord.map_coord_zero (0:I) rfl,mul_zero]
  unfold actualF5 RR.localF5
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul,L,R]
  ring

def bothVec(E F:M):J→XX
  | .inl i=>leftVec E i
  | .inr i=>rightVec F i
theorem actual_F5_mixed(A B:Patch)(x:XX)(E F:M)(f:ℝ)(b:I→J)
    (hl:∃i k,b i=Sum.inl k)(hr:∃j k,b j=Sum.inr k):
    actualF5 A B f x (fun i=>bothVec E F (b i))=0:=by
  obtain ⟨i,k,hi⟩:=hl
  obtain ⟨j,l,hj⟩:=hr
  have Z1: (fun i=> (bothVec E F (b i)).1) j=0:=by simp [bothVec,hj,rightVec]
  have Z2: (fun i=> (bothVec E F (b i)).2) i=0:=by simp [bothVec,hi,leftVec]
  have L:RR.sector RR.bulkProj (volume A) x (fun i=>bothVec E F (b i))=0:=by
    change volume A x.1*RR.volCoord (fun i=>(bothVec E F (b i)).1)=0
    rw [RR.volCoord.map_coord_zero j Z1,mul_zero]
  have R:RR.sector RR.angularProj (volume B) x (fun i=>bothVec E F (b i))=0:=by
    change volume B x.2*RR.volCoord (fun i=>(bothVec E F (b i)).2)=0
    rw [RR.volCoord.map_coord_zero i Z2,mul_zero]
  unfold actualF5 RR.localF5
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul,L,R,mul_zero,add_zero]

#print axioms actual_F5_closed
#print axioms actual_F5_on_left
#print axioms actual_F5_on_right
#print axioms actual_F5_mixed
end AdS5CFT4.Gauge.IIBProduct
