import AdS5CFT4.SUSY.USp8Primitive
import Mathlib.LinearAlgebra.Trace
/-! Character of an equivariantly split exact sequence, measured by
linear trace. Used on actual symplectic exterior primitive spaces.
The section will be the genuine Lefschetz right inverse. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open LinearMap
section Split
variable {V W:Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
 [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
variable (f:V→ₗ[ℂ] W)(s:W→ₗ[ℂ] V)
def kerProj (h:∀w,f (s w)=w):V→ₗ[ℂ] f.ker:=
 (LinearMap.id-s.comp f).codRestrict f.ker (by intro x;change f (x-s (f x))=0;rw [map_sub,h,sub_self])
def kerEnd (A:Module.End ℂ V)(B:Module.End ℂ W)(H:∀x,f (A x)=B (f x)):Module.End ℂ f.ker:=
 A.restrict (by intro x hx;change f (A x)=0;change f x=0 at hx;rw [H,hx,map_zero])
lemma projection_split (h:∀w,f (s w)=w):
 f.ker.subtype.comp (kerProj f s h)+s.comp f=LinearMap.id:=by
 ext x
 change x-s (f x)+s (f x)=x
 abel
lemma projection_kernel (h:∀w,f (s w)=w)(x:f.ker):kerProj f s h (f.ker.subtype x)=x:=by
 apply Subtype.ext
 change (x:V)-s (f x)=x
 rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]
theorem split_character (h:∀w,f (s w)=w)(A:Module.End ℂ V)(B:Module.End ℂ W)
 (H:∀x,f (A x)=B (f x)) :
 LinearMap.trace ℂ f.ker (kerEnd f A B H)=LinearMap.trace ℂ V A-LinearMap.trace ℂ W B:=by
 let pr:=kerProj f s h
 let inc:=f.ker.subtype
 have split:inc.comp pr+s.comp f=LinearMap.id:=projection_split f s h
 have E:pr.comp (A.comp inc)=kerEnd f A B H:=by
  ext x
  change (pr (A x):V)=A x
  change A (x:V)-s (f (A x))=A x
  rw [H,LinearMap.mem_ker.mp x.property,map_zero,map_zero,sub_zero]
 have F:f.comp (A.comp s)=B:=by
  ext w
  change f (A (s w))=B w
  rw [H,h]
 have R:A=(A.comp inc).comp pr+(A.comp s).comp f:=by
  rw [LinearMap.comp_assoc,LinearMap.comp_assoc,←LinearMap.comp_add,split,LinearMap.comp_id]
 have T:LinearMap.trace ℂ V A=LinearMap.trace ℂ f.ker (kerEnd f A B H)+LinearMap.trace ℂ W B:=by
  calc
   _=LinearMap.trace ℂ V ((A.comp inc).comp pr+(A.comp s).comp f):=congrArg (LinearMap.trace ℂ V) R
   _=LinearMap.trace ℂ f.ker (kerEnd f A B H)+LinearMap.trace ℂ W B:=by
    rw [map_add,LinearMap.trace_comp_comm' pr (A.comp inc),LinearMap.trace_comp_comm' f (A.comp s),E,F]
 rw [T]
 abel
end Split
#print axioms split_character
end AdS5CFT4.SUSY.USp8
