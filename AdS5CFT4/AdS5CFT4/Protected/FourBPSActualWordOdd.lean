import AdS5CFT4.SUSY.WordQHomotopy
import AdS5CFT4.SUSY.StressFermionSigns
/-! Generic true finite-word supercharge basis action for the two
selected R labels of a half-BPS primary, with both spin components.
The prefix phase is the actual exterior parity of each preceding
site. We use the original singleton operators and PiTensorProduct,
not a new counting model. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt actual_sign_int)
open Finset
open scoped TensorProduct

def activeQ(ch:Bool)(s:Fin 2):Op:=if ch then Q s 1 else Qbar s 2
def shiftB(ch:Bool)(s:Fin 2):BI→₀ℕ:=if ch then aStep s else bStep s
def qAdvance(ch:Bool)(s:Fin 2)(p:Occupation):Occupation:=
 (p.1+shiftB ch s,if ch then p.2.erase 1 else insert 2 p.2)
def qCoefficient(ch:Bool)(p:Occupation):ℤ:=
 if ch then if 1∈p.2 then signInt 1 (p.2.erase 1) else 0
 else signInt 2 p.2

theorem physical_one_site(ch:Bool)(s:Fin 2)(p:Occupation):
 activeQ ch s (basis p)=(qCoefficient ch p:ℂ) • basis (qAdvance ch s p):=by
 rcases p with ⟨m,f⟩
 cases ch
 · unfold activeQ qCoefficient qAdvance shiftB
   simp only [Bool.false_eq_true,if_false]
   unfold Qbar
   rw [Module.End.mul_apply,fCreate_basis,map_smul,create_basis,actual_sign_int]
   rfl
 · unfold activeQ qCoefficient qAdvance shiftB
   simp only [if_true]
   unfold Q
   rw [Module.End.mul_apply]
   by_cases h:1∈f
   · rw [if_pos h,fAnnih_basis_present 1 m f h,map_smul,create_basis,actual_sign_int]
     rfl
   · rw [if_neg h,fAnnih_basis_absent 1 m f h,map_zero,Int.cast_zero,zero_smul]

def prefixCoeff{n:ℕ}(j:Fin n)(p:WordOcc n)(ch:Bool)(i:Fin n):ℂ:=
 if i=j then (qCoefficient ch (p j):ℂ)
 else if i<j then (-1:ℂ)^(p i).2.card else 1
def siteCoeff{n:ℕ}(j:Fin n)(p:WordOcc n)(ch:Bool):ℂ:=∏i:Fin n,prefixCoeff j p ch i

theorem original_site_basis{n:ℕ}(ch:Bool)(s:Fin 2)(j:Fin n)(p:WordOcc n):
 oddSite j (activeQ ch s) (wordBasis n p)=
 siteCoeff j p ch • wordBasis n (Function.update p j (qAdvance ch s (p j))):=by
 rw [wordBasis_read,wordBasis_read]
 unfold oddSite siteCoeff
 rw [PiTensorProduct.map_tprod]
 have E:(fun i=>prefixFamily j (activeQ ch s) i (basis (p i)))=
    fun i=>prefixCoeff j p ch i • basis (Function.update p j (qAdvance ch s (p j)) i):=by
   funext i
   by_cases h:i=j
   · subst i;simp [prefixCoeff,oddFamily_here,physical_one_site]
   · by_cases H:i<j
     · simp [prefixCoeff,h,H,oddFamily_before i j _ H,Function.update_of_ne h,parity_read]
     · have hj:i>j := lt_of_le_of_ne (le_of_not_gt H) (Ne.symm h)
       simp [prefixCoeff,h,H,oddFamily_after i j _ hj,Function.update_of_ne h]
 rw [E,MultilinearMap.map_smul_univ]
 simp

theorem original_word_basis{n:ℕ}(ch:Bool)(s:Fin 2)(p:WordOcc n):
 wordOdd n (activeQ ch s) (wordBasis n p)=
 ∑j:Fin n,siteCoeff j p ch • wordBasis n (Function.update p j (qAdvance ch s (p j))):=by
 unfold wordOdd
 simp only [LinearMap.sum_apply,original_site_basis]

#print axioms physical_one_site
#print axioms original_site_basis
#print axioms original_word_basis
end AdS5CFT4.Protected.FourBPS
