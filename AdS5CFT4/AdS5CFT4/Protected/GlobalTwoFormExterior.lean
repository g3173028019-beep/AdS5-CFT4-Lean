import AdS5CFT4.Protected.GlobalTwoFormHodge
import AdS4CFT3.RoundCoframe
/-! Literal exterior derivative in the product of the two Cartesian
(t,ρ) directions and the actual round quaternion frame. The old
round curl convention is minus the natural ordered-frame Hodge;
here dθ0=−2 θ1∧θ2 in the natural ordered angular frame. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Finset Complex Matrix
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff)
open scoped Classical Quaternion

def angularSeed:OneForm:=fromCart (fun i _=>if i=0 then 1 else 0)
theorem seed_coordinate(q:H)(hq:‖q‖=1)(i:Fin 3):
 component angularSeed i q=(if i=0 then 1 else 0):=by
 have H:q≠0:=by intro E;rw [E,norm_zero] at hq;norm_num at hq
 exact component_fromCart _ i H
theorem seed_curl(q:H)(hq:‖q‖=1):
 geoCurl angularSeed q=(![2,0,0]:Fin 3→ℂ):=by
 have H:q≠0:=by intro E;rw [E,norm_zero] at hq;norm_num at hq
 rw [angularSeed,fromCart_curl H (fun i=>by fun_prop)]
 funext i;fin_cases i <;>simp [cartCurl,E]
theorem actual_dSeed(q:H)(hq:‖q‖=1):
 AdS4CFT3.OneLoop.Frame.geoCurl angularSeed q 0=2:=by
 rw [seed_curl q hq];rfl

def angularIndex(i:Idx):Fin 3:=⟨i.val-2,by omega⟩
def comm(i j k:Idx):ℂ:=if ((2:ℕ) ≤ i.val) ∧ ((2:ℕ) ≤ j.val) ∧ ((2:ℕ) ≤ k.val) then
  (2*eps (angularIndex i) (angularIndex j) (angularIndex k):ℝ) else 0
def fullB(f g h:ℂ):Matrix Idx Idx ℂ:=
 !![0,0,f,0,0;0,0,g,0,0;-f,-g,0,0,0;0,0,0,0,h;0,0,0,-h,0]
def partialB(ft gt ht fr gr hr:ℂ)(i:Idx):Matrix Idx Idx ℂ:=
 if i=0 then fullB ft gt ht else if i=1 then fullB fr gr hr else 0

/-- The exterior derivative in the actual frame: the three ordinary
derivative terms and the three original Lie-bracket corrections. -/
def extRow(f g h ft gt ht fr gr hr:ℂ)(i j k:Idx):ℂ:=
 partialB ft gt ht fr gr hr i j k
 -partialB ft gt ht fr gr hr j i k
 +partialB ft gt ht fr gr hr k i j
 -(∑a:Idx,comm i j a*fullB f g h a k)
 +(∑a:Idx,comm i k a*fullB f g h a j)
 -(∑a:Idx,comm j k a*fullB f g h a i)

def rowTriple:Fin 10→Idx×Idx×Idx:=
 ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),
   (1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def rowSlot(r:Fin 10):Slot:={(rowTriple r).1,(rowTriple r).2.1,(rowTriple r).2.2}
lemma row_select:∀r:Fin 10,(rowSlot r=trY↔r=0)∧(rowSlot r=tStarY↔r=5)∧(rowSlot r=rStarY↔r=8):=by decide

theorem true_exterior_rows(f g h ft gt ht fr gr hr:ℂ)(r:Fin 10):
 extRow f g h ft gt ht fr gr hr (rowTriple r).1 (rowTriple r).2.1 (rowTriple r).2.2=
 three (gt-fr) (ht+2*f) (hr+2*g) {(rowTriple r).1,(rowTriple r).2.1,(rowTriple r).2.2}:=by
 change _=three _ _ _ (rowSlot r)
 unfold three
 simp only [(row_select r).1,(row_select r).2.1,(row_select r).2.2]
 fin_cases r <;>norm_num [extRow,comm,angularIndex,fullB,partialB,rowTriple,eps,
    Fin.sum_univ_five] <;>ring

#print axioms seed_curl
#print axioms true_exterior_rows
end AdS5CFT4.Protected.GlobalTwoForm
