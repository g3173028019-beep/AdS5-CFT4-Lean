import AdS5CFT4.SUSY.PWMMVectorProjectors
import AdS5CFT4.SUSY.RankHardGaugeCart
/-! Orbital-Casimir eigenspaces are actually preserved by the new
vector projectors; the null branch at positive ℓ is EXACTLY the
image of the original infinitesimal gauge action in that sector,
not merely a zero eigenvalue counted as a physical mode. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open Localization.N1StarFuzzyAlgebra
theorem C_comm_L(k:ℕ)(i:Fin 3)(w:Mat k):orbitalC k (L k i w)=L k i (orbitalC k w):=by
 let A:=L k 0
 let B:=L k 1
 let C:=L k 2
 fin_cases i
 · exact RankHard.Casimir_first A B C (L01 k) (L20 k) w
 · change A (A (B w))+B (B (B w))+C (C (B w))=B (A (A w)+B (B w)+C (C w))
   calc
    _=B (B (B w))+C (C (B w))+A (A (B w)):=by abel
    _=B (B (B w)+C (C w)+A (A w)):=RankHard.Casimir_first B C A (L12 k) (L01 k) w
    _=_:=by rw [show B (B w)+C (C w)+A (A w)=A (A w)+B (B w)+C (C w) by abel]
 · change A (A (C w))+B (B (C w))+C (C (C w))=C (A (A w)+B (B w)+C (C w))
   calc
    _=C (C (C w))+A (A (C w))+B (B (C w)):=by abel
    _=C (C (C w)+A (A w)+B (B w)):=RankHard.Casimir_first C A B (L20 k) (L12 k) w
    _=_:=by rw [show C (C w)+A (A w)+B (B w)=A (A w)+B (B w)+C (C w) by abel]
lemma C_add(k:ℕ)(u v:Mat k):orbitalC k (u+v)=orbitalC k u+orbitalC k v:=by
 simp [orbitalC,map_add] <;>abel
lemma C_sub(k:ℕ)(u v:Mat k):orbitalC k (u-v)=orbitalC k u-orbitalC k v:=by
 simp [orbitalC,map_sub] <;>abel
lemma C_smul(k:ℕ)(c:ℂ)(u:Mat k):orbitalC k (c • u)=c • orbitalC k u:=by
 simp [orbitalC,map_smul,smul_add]
lemma vecC_add(k:ℕ)(a b:XYZ k):vecC k (a+b)=vecC k a+vecC k b:=by funext i;exact C_add k _ _
lemma vecC_sub(k:ℕ)(a b:XYZ k):vecC k (a-b)=vecC k a-vecC k b:=by funext i;exact C_sub k _ _
lemma vecC_smul(k:ℕ)(c:ℂ)(a:XYZ k):vecC k (c • a)=c • vecC k a:=by funext i;exact C_smul k _ _
theorem vecC_curl(k:ℕ)(a:XYZ k):vecC k (curl k a)=curl k (vecC k a):=by
 funext i
 simp only [vecC,curl,C_smul,C_sub,C_comm_L]
theorem projection_preserves(k:ℕ)(c r u v:ℂ)(a:XYZ k)(h:vecC k a=c • a):
 vecC k (projection k r u v a)=c • projection k r u v a:=by
 have N:vecC k (numerator k u v a)=numerator k u v (vecC k a):=by
  unfold numerator T2
  simp_rw [vecC_add,vecC_sub,vecC_smul,vecC_curl]
 have S:numerator k u v (c • a)=c • numerator k u v a:=by
  unfold numerator T2
  rw [curl_smul,curl_smul]
  simp only [curl_smul,smul_add,smul_sub,smul_smul]
  module
 unfold projection
 rw [vecC_smul,N,h,S,smul_comm]
lemma gGrad_smul(k:ℕ)(c:ℂ)(w:Mat k):gGrad k (c • w)=c • gGrad k w:=by
 funext i;exact map_smul _ _ _
theorem middle_is_gradient(k:ℕ)(c:ℂ)(hc:c≠0)(a:XYZ k)(h:vecC k a=c • a)(e:curl k a= -a):
 ∃w:Mat k,a=gGrad k w:=by
 have N:curl k (-a)= -curl k a:=by
  rw [show -a=(-1:ℂ) • a by simp,curl_smul,neg_one_smul]
 have H:=curl_square_identity k a
 rw [e,N,e,neg_neg,add_neg_cancel,h] at H
 have G:c • a=gGrad k (gDiv k a):=sub_eq_zero.mp H.symm
 refine ⟨c⁻¹ • gDiv k a,?_⟩
 rw [gGrad_smul,←G,smul_smul,inv_mul_cancel₀ hc,one_smul]
theorem actual_middle_gauge(k l:ℕ)(hl:0<l)(a:XYZ k)
 (h:vecC k a=((l:ℂ)*(l+1)) • a):
 ∃w:Mat k,mid k l a=gGrad k w:=by
 have C:((l:ℂ)*(l+1))≠0:=by
  apply mul_ne_zero
  · exact_mod_cast (Nat.ne_of_gt hl)
  · exact_mod_cast (Nat.succ_ne_zero l)
 apply middle_is_gradient k _ C
 · exact projection_preserves k _ _ _ _ a h
 · simpa only [neg_one_smul] using (actual_curl_branches k l a h).2.1
/-- The actual original gauge variation at the fuzzy background is
the commutator gradient multiplied by its nonzero physical factor. -/
theorem original_gauge_vector(R:ℝ)(k:ℕ)(w:CMat k)(i:Fin 3):
 Complex.I • AdS5CFT4.Gauge.bracket w (vacuum R k i)=
 (Complex.I*α R) • gGrad k w i:=by
 unfold vacuum gGrad
 rw [show AdS5CFT4.Gauge.bracket w ((-α R) • J k i)=
     (-α R) • AdS5CFT4.Gauge.bracket w (J k i) by
       simp [AdS5CFT4.Gauge.bracket,smul_sub]]
 rw [bracket_skew_pw w (J k i),smul_neg,neg_smul,neg_neg,smul_smul]
 rfl
#print axioms C_comm_L
#print axioms projection_preserves
#print axioms actual_middle_gauge
#print axioms original_gauge_vector
end AdS5CFT4.SUSY.PWMM
