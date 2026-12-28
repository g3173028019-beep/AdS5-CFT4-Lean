import AdS5CFT4.SUSY.AnalyticWardDegrees
import AdS5CFT4.SUSY.AnalyticWardDictionary

/-! Leading Ward law follows mathematically from the supplied
coefficientwise bosonic derivatives and the literal degrees of
the odd generator's vector/multiplication terms. They act on
the actual exterior algebra, so no independence of projected
odd degrees is assumed without proof. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]

def coLin(s:Finset I):Grass R I→ₗ[R]R:=
 (Finsupp.lapply s).comp grassBasis.repr.toLinearMap
lemma coLin_apply(s:Finset I)(f:Grass R I):coLin s f=coeff f s:=rfl
lemma coeff_injective {f g:Grass R I}(h:∀s:Finset I,coeff f s=coeff g s):f=g:=by
 calc
  _=∑s:Finset I,coeff f s • grassBasis s:=(basis_sum f).symm
  _=∑s:Finset I,coeff g s • grassBasis s:=by simp_rw [h]
  _=_:=basis_sum g

def partLin(d:ℕ):Grass R I→ₗ[R]Grass R I:=
 ∑s:Finset I,if s.card=d then (coLin s).smulRight (grassBasis s) else 0
lemma partLin_apply(d:ℕ)(f:Grass R I):partLin d f=part d f:=by
 unfold partLin part
 rw [LinearMap.sum_apply]
 apply Finset.sum_congr rfl
 intro s hs
 by_cases h:s.card=d <;>simp [h,coLin_apply]
lemma part_add(d:ℕ)(f g:Grass R I):part d (f+g)=part d f+part d g:=by
 simp_rw [←partLin_apply];exact map_add _ _ _
lemma part_zero(d:ℕ):part (I:=I) (R:=R) d 0=0:=by rw [←partLin_apply,map_zero]
lemma part_of_homogeneous_same {d:ℕ}{f:Grass R I}(h:homogeneous d f):part d f=f:=by
 apply coeff_injective;intro s
 rw [coeff_part]
 by_cases H:s.card=d <;>simp [H,h s]
lemma part_of_homogeneous_diff {d k:ℕ}{f:Grass R I}(h:homogeneous k f)(ne:d≠k):part d f=0:=by
 apply coeff_injective;intro s
 rw [coeff_part]
 by_cases H:s.card=d
 · rw [if_pos H,h s (H.trans_ne ne)];simp [coeff]
 · simp [H,coeff]
lemma part_low_zero {f:Grass R I}{d k:ℕ}
 (h:∀s:Finset I,s.card<d→coeff f s=0)(hk:k<d):part k f=0:=by
 apply coeff_injective;intro s
 rw [coeff_part]
 by_cases H:s.card=k
 · rw [if_pos H,h s (H ▸ hk)];simp [coeff]
 · simp [H,coeff]

lemma sum_parts(f:Grass R I)(m:ℕ)(hm:Fintype.card I<m):
 ∑d∈Finset.range m,part d f=f:=by
 apply coeff_injective
 intro s
 change coLin s (∑d∈Finset.range m,part d f)=_
 rw [map_sum]
 simp only [coLin_apply,coeff_part]
 rw [Finset.sum_eq_single s.card]
 · simp
 · intro k hk hks
   simp [Ne.symm hks]
 · exact fun hs=>False.elim (hs (Finset.mem_range.mpr ((Finset.card_le_univ s).trans_lt hm)))

lemma homogeneous_add {d:ℕ}{f g:Grass R I}(hf:homogeneous d f)(hg:homogeneous d g):
 homogeneous d (f+g):=by
 apply homogeneous_of_euler
 rw [map_add,euler_homogeneous hf,euler_homogeneous hg,smul_add]
lemma homogeneous_smul {d:ℕ}{f:Grass R I}(hf:homogeneous d f)(a:R):homogeneous d (a • f):=by
 apply homogeneous_of_euler
 rw [map_smul,euler_homogeneous hf,smul_smul,smul_smul,mul_comm]
lemma homogeneous_sum {J:Type*}(S:Finset J){k:ℕ}(g:J→Grass R I)
 (h:∀j∈S,homogeneous k (g j)):homogeneous k (∑j∈S,g j):=by
 apply homogeneous_of_euler
 rw [map_sum,Finset.smul_sum]
 exact Finset.sum_congr rfl (fun j hj=>euler_homogeneous (h j hj))
lemma directional_degree(v:OddVec R I){d:ℕ}{f:Grass R I}(hd:0<d)(hf:homogeneous d f):
 homogeneous (d-1) (directionalContract v f):=
 homogeneous_sum _ _ (fun i _=>homogeneous_smul (homogeneous_pick hd hf i) _)

/-- A concrete Ward vector field has a constant plus quadratic odd
block, a linear bosonic block, and a linear weight multiplier. The
coefficient derivatives preserve the odd exterior degree. All of
the declared quadratic/linear coefficient shapes are checked by
the actual supermatrix polynomial in AnalyticWardBlocks. -/
theorem odd_ward_higher {J:Type*}[Fintype J]
 (v:OddVec R I)(quad:I→Grass R I)(bos:J→Grass R I)(w:Grass R I)
 (D:J→Grass R I→Grass R I)
 (q:∀i,homogeneous 2 (quad i))(b:∀j,homogeneous 1 (bos j))(hw:homogeneous 1 w)
 (pres:∀j k f,homogeneous k f→homogeneous k (D j f))
 {k:ℕ}{f:Grass R I}(hk:0<k)(hf:homogeneous k f):
 homogeneous (k+1) ((∑i:I,quad i*pick i f)+(∑j:J,bos j*D j f)+w*f):=by
 apply homogeneous_add (homogeneous_add ?_ ?_) ?_
 · apply homogeneous_sum;intro i hi
   have H:=homogeneous_mul (q i) (homogeneous_pick hk hf i)
   convert H using 1;omega
 · apply homogeneous_sum;intro j hj
   have H:=homogeneous_mul (b j) (pres j k f hf)
   simpa [Nat.add_comm] using H
 · simpa [Nat.add_comm] using homogeneous_mul hw hf

/-- Additive Ward operators whose remaining terms raise the
degree by one obey the exact leading law, including d beyond
the finite number of Grassmann generators. -/
theorem law_of_higher {U:Type*}(orbit:U→OddVec R I)(W:U→Grass R I→+Grass R I)
 (higher:∀u k f,0<k→homogeneous k f→
   homogeneous (k+1) (W u f-directionalContract (orbit u) f))
 (u:U)(d:ℕ)(f:Grass R I)(hd:0<d)
 (lower:∀s:Finset I,s.card<d→coeff f s=0):
 part (d-1) (W u f)=directionalContract (orbit u) (part d f):=by
 let m:=max (d+1) (Fintype.card I+1)
 have hm:Fintype.card I<m:=by unfold m;omega
 have hdM:d<m:=by unfold m;omega
 have E:∀k:ℕ,part (d-1) (W u (part k f))=
   if k=d then directionalContract (orbit u) (part d f) else 0:=by
  intro k
  by_cases h:k<d
  · rw [part_low_zero lower h,map_zero,part_zero]
    simp [Nat.ne_of_lt h]
  have hk:0<k:=by omega
  have H:=part_homogeneous k f
  have Q:=higher u k (part k f) hk H
  have C:=directional_degree (orbit u) hk H
  have drop:W u (part k f)=(W u (part k f)-directionalContract (orbit u) (part k f))+
    directionalContract (orbit u) (part k f):=by abel
  rw [drop,part_add,part_of_homogeneous_diff Q (by omega),zero_add]
  by_cases hkd:k=d
  · subst k;rw [if_pos rfl,part_of_homogeneous_same C]
  · rw [if_neg hkd,part_of_homogeneous_diff C (by omega)]
 conv_lhs=>rw [←sum_parts f m hm]
 rw [map_sum,←partLin_apply,map_sum]
 simp only [partLin_apply,E]
 rw [Finset.sum_eq_single d]
 · simp
 · intro k hk hkd;simp [hkd]
 · exact fun hn=>False.elim (hn (Finset.mem_range.mpr hdM))

/-- Literal vector-field form with supplied degree-preserving
bosonic derivatives. For the actual orbit, its constant part is
fixed by the independent fractional-action computation. -/
theorem law_of_vector_field {U J:Type*}[Fintype J](orbit:U→OddVec R I)
 (W:U→Grass R I→+Grass R I)
 (quad:U→I→Grass R I)(bos:U→J→Grass R I)(w:U→Grass R I)
 (D:J→Grass R I→Grass R I)
 (q:∀u i,homogeneous 2 (quad u i))(b:∀u j,homogeneous 1 (bos u j))(hw:∀u,homogeneous 1 (w u))
 (pres:∀j k f,homogeneous k f→homogeneous k (D j f))
 (actual:∀u f,W u f=directionalContract (orbit u) f+
   ((∑i:I,quad u i*pick i f)+(∑j:J,bos u j*D j f)+w u*f))
 (u:U)(d:ℕ)(f:Grass R I)(hd:0<d)(lower:∀s:Finset I,s.card<d→coeff f s=0):
 part (d-1) (W u f)=directionalContract (orbit u) (part d f):=by
 apply law_of_higher orbit W ?_ u d f hd lower
 intro a k F hk hF
 rw [actual,add_sub_cancel_left]
 exact odd_ward_higher (orbit a) (quad a) (bos a) (w a) D (q a) (b a) (hw a) pres hk hF

#print axioms odd_ward_higher
#print axioms law_of_higher
#print axioms law_of_vector_field
end AdS5CFT4.SUSY.AnalyticWard
