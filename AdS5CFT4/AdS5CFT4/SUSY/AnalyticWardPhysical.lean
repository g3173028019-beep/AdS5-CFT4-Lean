import AdS5CFT4.SUSY.AnalyticWardCoordinates

/-! Actual analytic superspace coefficient matrices at each of n≤4
points. λ,π really are the 8n independent odd generators; all x,y
and generator parameters belong to the scalar coefficient field.
The following ordinary-ring sign convention follows δX=B+AX+XD+XCX.
Changing the external odd parameter-placement signs leaves all
degree arguments unchanged, but the physical Ward input must use
consistent signs. Nonperturbative quantum Ward equations, contact
terms and normalization remain outside the construction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {n:ℕ}(h:n≤4){I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
variable (e:I≃Bool×Prefix n)
abbrev UPar:=Params K×Params K

def XX(i:Fin n):M2 (Grass K I):=liftMat (xGeneric (Fin.castLE h i))
def YY(i:Fin n):M2 (Grass K I):=liftMat (yGeneric (Fin.castLE h i))
def LL(i:Fin n):M2 (Grass K I):=oddMat (fun a b=>e.symm (false,i,a,b))
def PP(i:Fin n):M2 (Grass K I):=oddMat (fun a b=>e.symm (true,i,a,b))
def Aupper(U:UPar)(k:Fin 4):M2 (Grass K I):=liftMat (asMat U.1 k)
def Alower(U:UPar)(k:Fin 4):M2 (Grass K I):=liftMat (asMat U.2 k)

/-- Parameters are ordered B,A,D,C, as in the proven orbit map. -/
def Quad(U:UPar)(j:I):Grass K I:=
 let q:=e j
 if q.1 then ((PP e q.2.1*Aupper U 3*PP e q.2.1):M2 (Grass K I)) q.2.2.1 q.2.2.2
 else ((LL e q.2.1*Alower U 3*LL e q.2.1):M2 (Grass K I)) q.2.2.1 q.2.2.2
def BosLin(U:UPar)(q:Bool×Prefix n):Grass K I:=
 let i:=q.2.1
 if q.1 then
   (Alower U 1*LL e i+PP e i*Aupper U 2+
      (YY h i*Alower U 3*LL e i+PP e i*Aupper U 3*YY h i):M2 (Grass K I)) q.2.2.1 q.2.2.2
 else
   (Aupper U 1*PP e i+LL e i*Alower U 2+
      (LL e i*Alower U 3*XX h i+XX h i*Aupper U 3*PP e i):M2 (Grass K I)) q.2.2.1 q.2.2.2
def Weight(q:Fin n→K)(U:UPar):Grass K I:=
 ∑i:Fin n,q i • ((LL e i*Alower U 3).trace-(PP e i*Aupper U 3).trace)

lemma upper_quad_deg(U:UPar)(i:Fin n):matDegree 2 (LL e i*Alower U 3*LL e i):=
 mat_mul (mat_mul (oddMat_deg _) (liftMat_deg _)) (oddMat_deg _)
lemma lower_quad_deg(U:UPar)(i:Fin n):matDegree 2 (PP e i*Aupper U 3*PP e i):=
 mat_mul (mat_mul (oddMat_deg _) (liftMat_deg _)) (oddMat_deg _)
theorem quad_deg(U:UPar)(j:I):homogeneous 2 (Quad e U j):=by
 unfold Quad
 dsimp only
 split
 · exact lower_quad_deg e U _ _ _
 · exact upper_quad_deg e U _ _ _
def complete_shapes(U:UPar)(i:Fin n):=
 coordinate_shapes (XX h i) (YY h i) (LL e i) (PP e i)
  (Aupper U 1) (Aupper U 0) (Aupper U 3) (Aupper U 2)
  (Alower U 1) (Alower U 0) (Alower U 3) (Alower U 2)
  (liftMat_deg _) (liftMat_deg _) (oddMat_deg _) (oddMat_deg _)
  (liftMat_deg _) (liftMat_deg _) (liftMat_deg _) (liftMat_deg _)
  (liftMat_deg _) (liftMat_deg _) (liftMat_deg _) (liftMat_deg _)
theorem bos_deg(U:UPar)(q:Bool×Prefix n):homogeneous 1 (BosLin h e U q):=by
 unfold BosLin
 dsimp only
 split
 · exact (complete_shapes h e U q.2.1).2.1 _ _
 · exact (complete_shapes h e U q.2.1).1 _ _
theorem weight_deg(q:Fin n→K)(U:UPar):homogeneous 1 (Weight e q U):=
 homogeneous_sum _ _ (fun i hi=>homogeneous_smul
  (homogeneous_sub (mat_trace (mat_mul (oddMat_deg _) (liftMat_deg _)))
    (mat_trace (mat_mul (oddMat_deg _) (liftMat_deg _)))) (q i))


/-- The physical Ward equation is supplied for the literal
analytic coordinate vector field and the supplied additive
bosonic-coefficient derivatives. The leading law is now a
consequence of the representation and finite decomposition. -/
theorem literal_leading (q:Fin n→K)(D:Bool×Prefix n→K→+K)
 (W:UPar→Grass K I→+Grass K I)
 (actual:∀U f,W U f=directionalContract (actualOrbit h e U) f+
   ((∑j:I,Quad e U j*pick j f)+
    (∑p:Bool×Prefix n,BosLin h e U p*coefficientDiff (D p) f)+Weight e q U*f)):
 LeadingLaw h e W:=by
 intro U d f hd lower
 exact law_of_vector_field (actualOrbit h e) W (Quad e) (BosLin h e) (Weight e q)
   (fun p=>coefficientDiff (D p)) (quad_deg e) (bos_deg h e) (weight_deg e q)
   (fun p k g hg=>coefficientDiff_preserves (D p) hg) actual U d f hd lower

theorem literal_no_nilpotent (q:Fin n→K)(D:Bool×Prefix n→K→+K)
 (W:UPar→Grass K I→+Grass K I)
 (actual:∀U f,W U f=directionalContract (actualOrbit h e U) f+
   ((∑j:I,Quad e U j*pick j f)+
    (∑p:Bool×Prefix n,BosLin h e U p*coefficientDiff (D p) f)+Weight e q U*f))
 (f:Grass K I)(body:coeff f ∅=0)(ward:∀U,W U f=0):f=0:=
 actual_nilpotent_absence h e W (literal_leading h e q D W actual) f body ward

#print axioms literal_leading
#print axioms literal_no_nilpotent
end AdS5CFT4.SUSY.AnalyticWard
