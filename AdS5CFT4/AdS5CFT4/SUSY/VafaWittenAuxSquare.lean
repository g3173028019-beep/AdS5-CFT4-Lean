import AdS5CFT4.SUSY.VafaWittenFields
import AdS5CFT4.SUSY.KapustinWittenEnergy
/-! Selected bosonic localisation auxiliary square from the
Mathai-Quillen gauge fermion of hep-th/9702106 Eq.(3.5),(3.12).
For each actual real colour orthonormal component the source
auxiliary polynomial is H²+H s, with s=(sqrt(2) E1,-2 E2).
The negative eliminated polynomial, with the usual auxiliary
contour/sign choice, is s²/4. We retain that choice as physical
input; only this local bosonic part, not the entire Q-exact
action, is evaluated. The residual norms are actual positive
finite-colour Hilbert–Schmidt norms of independent forms.
-/
noncomputable section
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten AdS5CFT4.Gauge
lemma one_component_square(h s:ℂ):
 lengthSq h+realDot h s=lengthSq (h+(1/2:ℂ)*s)-lengthSq s/4:=by
 norm_num [lengthSq,realDot,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
 ring
theorem actual_auxiliary_min(s:ℂ):
 IsLeast ((fun h:ℂ=>lengthSq h+realDot h s) '' Set.univ) (-lengthSq s/4):=by
 constructor
 · refine ⟨-(1/2:ℂ)*s,Set.mem_univ _,?_⟩
   change lengthSq (-(1/2:ℂ)*s)+realDot (-(1/2:ℂ)*s) s=_
   rw [one_component_square]
   have E:-(1/2:ℂ)*s+(1/2:ℂ)*s=0:=by ring
   rw [E,(length_zero 0).2 rfl]
   ring
 · rintro _ ⟨h,_,rfl⟩
   change _≤lengthSq h+realDot h s
   rw [one_component_square]
   have :=length_nonneg (h+(1/2:ℂ)*s)
   linarith
def oneNorm{N:ℕ}(v:Ix→CM N):ℝ:=
 ∑a:Fin N,∑b:Fin N,∑i:Ix,lengthSq (v i a b)
lemma oneNorm_nonneg{N:ℕ}(v:Ix→CM N):0≤oneNorm v:=
 Finset.sum_nonneg fun _a _=>Finset.sum_nonneg fun _b _=>Finset.sum_nonneg fun _i _=>length_nonneg _
lemma oneNorm_zero{N:ℕ}(v:Ix→CM N):oneNorm v=0↔v=0:=by
 constructor
 · intro h
   unfold oneNorm at h
   funext i;apply Matrix.ext;intro a b
   have h1:∑b:Fin N,∑i:Ix,lengthSq (v i a b)=0:=
     (Finset.sum_eq_zero_iff_of_nonneg fun a _=>Finset.sum_nonneg fun b _=>
       Finset.sum_nonneg fun i _=>length_nonneg _).mp h a (Finset.mem_univ a)
   have h2:∑i:Ix,lengthSq (v i a b)=0:=
     (Finset.sum_eq_zero_iff_of_nonneg fun b _=>Finset.sum_nonneg fun i _=>
       length_nonneg _).mp h1 b (Finset.mem_univ b)
   exact (length_zero _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _=>length_nonneg _).mp h2 i (Finset.mem_univ i))
 · rintro rfl;simp [oneNorm,lengthSq]
def eliminated{N:ℕ}(r:Ix→CM N)(s:Two (CM N)):ℝ:=oneNorm r/2+formEnergy s
theorem actual_residual_zero{N:ℕ}(r:Ix→CM N)(s:Two (CM N)):
 eliminated r s=0↔r=0∧s=0:=by
 unfold eliminated
 constructor
 · intro h
   have R:=oneNorm_nonneg r
   have S:=energy_nonneg s
   exact ⟨(oneNorm_zero _).mp (by linarith),(energy_faithful _).mp (by linarith)⟩
 · rintro ⟨rfl,rfl⟩
   rw [(oneNorm_zero 0).2 rfl,(energy_faithful 0).2 rfl]
   ring
def physicalSquare{N:ℕ}(A:One N)(b:Three N)(C:M N)(x:Point):ℝ:=
 eliminated (fun i=>evColour x (first A b C i)) (fun k=>evColour x (second A b C k))
theorem actual_fields_zero{N:ℕ}(A:One N)(b:Three N)(C:M N):
 (∀x,physicalSquare A b C x=0)↔equations A b C:=by
 constructor
 · intro h
   have e:∀x, (fun i=>evColour x (first A b C i))=0∧
     (fun k=>evColour x (second A b C k))=0:=
      fun x=>(actual_residual_zero _ _).mp (h x)
   constructor
   · intro i
     apply Matrix.ext;intro a b
     apply Subtype.ext
     funext x
     have E:=congrFun (e x).1 i
     exact congrArg (fun M:CM N=>M a b) E
   · funext k
     apply Matrix.ext;intro a b
     apply Subtype.ext
     funext x
     have E:=congrFun (e x).2 k
     exact congrArg (fun M:CM N=>M a b) E
 · rintro ⟨h,g⟩ x
   apply (actual_residual_zero _ _).2
   simp [h,g];exact ⟨rfl,rfl⟩
#print axioms actual_auxiliary_min
#print axioms actual_residual_zero
#print axioms actual_fields_zero
end AdS5CFT4.SUSY.VafaWitten
