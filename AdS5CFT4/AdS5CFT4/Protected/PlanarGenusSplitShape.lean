import AdS5CFT4.Protected.PlanarGenusFirstCut
import AdS5CFT4.Protected.PlanarRawGenusRecursion

/-! The actual two-trace shapes are exactly the unordered positive
 splits of the fixed charge. Distinctness follows from literal
 cycle type (including singleton corrections) and full coverage
 from the original orbit decomposition and measured planar Gram.
 Every first mixing coefficient and planar double-trace norm are
 read independently from original Ward and color-loop integrals. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Equiv Finset Filter
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.TraceSplit (tr)
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS5CFT4.Protected.ExtremeTrace (blocks transport transport_type transport_trace actual_pair cyclePart cycles_of_blocks membership group)
open AdS5CFT4.Protected.RawGenus (raw_triple_reverse_limit)
open AdS5CFT4.Protected.Planar (leading_self)
open scoped Classical Topology
local instance genusSplitFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusSplitEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

abbrev Split(p:ℕ):={a:Fin p // 0<a.val}

def leftCharge{p:ℕ}(a:Split p):ℕ:=a.val.val
def rightCharge{p:ℕ}(a:Split p):ℕ:=p-leftCharge a
lemma left_pos{p:ℕ}(a:Split p):0<leftCharge a:=a.property
lemma left_lt{p:ℕ}(a:Split p):leftCharge a<p:=a.val.isLt
lemma right_pos{p:ℕ}(a:Split p):0<rightCharge a:=by have:=left_lt a;unfold rightCharge;omega
lemma right_lt{p:ℕ}(a:Split p):rightCharge a<p:=by have:=left_pos a;unfold rightCharge;omega
lemma split_sum{p:ℕ}(a:Split p):leftCharge a+rightCharge a=p:=Nat.add_sub_of_le (left_lt a).le

def complementCut{p:ℕ}(a:Split p):Split p:=⟨⟨rightCharge a,right_lt a⟩,right_pos a⟩
lemma complement_left{p:ℕ}(a:Split p):leftCharge (complementCut a)=rightCharge a:=rfl
lemma complement_right{p:ℕ}(a:Split p):rightCharge (complementCut a)=leftCharge a:=by
 unfold rightCharge;rw [complement_left];unfold rightCharge;have:=left_lt a;omega
lemma cut_ext{p:ℕ}{a b:Split p}(h:leftCharge a=leftCharge b):a=b:=Subtype.ext (Fin.ext h)

def splitShape{p:ℕ}(a:Split p):Shape p:=shape (transport (split_sum a) (blocks (leftCharge a) (rightCharge a)))
lemma split_type{p:ℕ}(a:Split p):(splitShape a).val=cyclePart (leftCharge a)+cyclePart (rightCharge a):=by
 change (transport (split_sum a) (blocks (leftCharge a) (rightCharge a))).cycleType=_
 rw [transport_type,cycles_of_blocks]

lemma split_ne_single{p:ℕ}(hp:2≤p)(a:Split p):splitShape a≠singleShape p:=by
 intro E
 have H:p∈(splitShape a).val:=by
  rw [E];change p∈(finRotate p).cycleType
  rw [cycleType_finRotate_of_le hp];simp
 rw [split_type] at H
 rcases Multiset.mem_add.mp H with H|H
 · have:=membership H;have:=left_lt a;omega
 · have:=membership H;have:=right_lt a;omega

lemma traceOf_split(N:ℕ){p:ℕ}(a:Split p):traceOf N (splitShape a)=group N (leftCharge a) (rightCharge a):=by
 rw [traceOf,splitShape,rep_literal,transport_trace,←actual_pair N _ _ (left_pos a) (right_pos a)]

lemma split_symm{p:ℕ}(a:Split p):splitShape (complementCut a)=splitShape a:=by
 apply Subtype.ext
 rw [split_type,split_type,complement_left,complement_right,add_comm]

lemma same_split_iff{p:ℕ}(a b:Split p):splitShape a=splitShape b ↔ a=b∨a=complementCut b:=by
 constructor
 · intro H
   have E:=congrArg Subtype.val H
   rw [split_type,split_type] at E
   have A:=left_pos a;have B:=right_pos a
   have S:=split_sum a;have T:=split_sum b
   by_cases h:2≤leftCharge a
   · have K:leftCharge a∈cyclePart (leftCharge b)+cyclePart (rightCharge b):=by rw [←E];simp [cyclePart,h]
     rcases Multiset.mem_add.mp K with I|I
     · exact Or.inl (cut_ext (membership I))
     · exact Or.inr (cut_ext ((membership I).trans (complement_left b).symm))
   · by_cases h':2≤rightCharge a
     · have K:rightCharge a∈cyclePart (leftCharge b)+cyclePart (rightCharge b):=by rw [←E];simp [cyclePart,h']
       rcases Multiset.mem_add.mp K with I|I
       · have Z:rightCharge a=leftCharge b:=membership I
         exact Or.inr (cut_ext (by rw [complement_left];omega))
       · have Z:rightCharge a=rightCharge b:=membership I
         exact Or.inl (cut_ext (by omega))
     · exact Or.inl (cut_ext (by have:=left_pos b;have:=right_pos b;omega))
 · rintro (rfl|rfl)
   · rfl
   · exact split_symm _

lemma literal_shape_equality{p:ℕ}(i j:Shape p)(H:∀N:ℕ,traceOf N i=traceOf N j):i=j:=by
 by_contra e
 have A:=actual_gram_limit p
 have B:Continuous (fun M:Matrix (Shape p) (Shape p) ℂ=>M i j):=continuous_apply_apply i j
 have C:Continuous (fun M:Matrix (Shape p) (Shape p) ℂ=>M i i):=continuous_apply_apply i i
 have E1:=B.continuousAt.tendsto.comp A
 have E2:=C.continuousAt.tendsto.comp A
 change Tendsto (fun N=>gramScale p N i j) atTop (𝓝 (limitGram p i j)) at E1
 change Tendsto (fun N=>gramScale p N i i) atTop (𝓝 (limitGram p i i)) at E2
 rw [limitGram_off p e] at E1
 rw [limitGram,Matrix.diagonal_apply_eq] at E2
 have F:(fun N=>gramScale p N i j)=(fun N=>gramScale p N i i):=by funext N;unfold gramScale;rw [←H N]
 rw [F] at E1
 exact leading_positive i (tendsto_nhds_unique E1 E2).symm

theorem every_double_shape_covered(p:ℕ)(i:Shape p)(h:cycles (rep i)=2):∃a:Split p,splitShape a=i:=by
 have e:=orbitList_length (rep i)
 rw [h] at e
 obtain ⟨a,b,E⟩:∃a b:ℕ,orbitList (rep i)=[a,b]:=by
  generalize hL:orbitList (rep i)=L at e
  cases L with
  | nil=>simp at e
  | cons a ls=>
    have K:ls.length=1:=by simp at e;omega
    obtain ⟨b,F⟩:=List.length_eq_one_iff.mp K
    exact ⟨a,b,by rw [F]⟩
 have A:0<a:=orbitList_pos (rep i) a (by rw [E];simp)
 have B:0<b:=orbitList_pos (rep i) b (by rw [E];simp)
 have T:=orbitList_sum (rep i)
 rw [E] at T;simp at T
 let c:Split p:=⟨⟨a,by omega⟩,A⟩
 have L:leftCharge c=a:=rfl
 have R:rightCharge c=b:=by unfold rightCharge;rw [L];omega
 refine ⟨c,literal_shape_equality _ _ (fun N=>?_ )⟩
 rw [traceOf_split N c,L,R,traceOf,←orbitList_product,E]
 simp [word_cons,group,word]

theorem split_first_coeff{p:ℕ}(hp:2≤p)(a:Split p):realCoeff (k:=1) (singleShape p) (splitShape a)=
 (p:ℝ)*(leftCharge a:ℝ)*(rightCharge a:ℝ):=by
 let c:=leftCharge a
 let d:=rightCharge a
 have T:=split_sum a
 change c+d=p at T
 have H:=actual_gram_first p (singleShape p) (splitShape a)
 rw [limitGram_off p (Ne.symm (split_ne_single hp a))] at H
 simp only [sub_zero] at H
 have B:=raw_triple_reverse_limit c d (left_pos a) (right_pos a)
 rw [T,show (c:ℂ)+(d:ℂ)=(p:ℂ) by exact_mod_cast T] at B
 have B2:Tendsto (fun N:ℕ=>(N:ℂ)*gramScale p N (singleShape p) (splitShape a)) atTop (𝓝 ((c:ℂ)*(d:ℂ)*(p:ℂ))) :=by
  apply B.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [gramScale,traceOf_single _ _ (by omega),traceOf_split]
  change Gaussian.inner (tr N p) (group N c d)/(N:ℂ)^(p-1)=
   (N:ℂ)*(Gaussian.inner (tr N p) (group N c d)/(N:ℂ)^p)
  have K:(N:ℂ)^p=(N:ℂ)^(p-1)*(N:ℂ):=by
   calc (N:ℂ)^p=(N:ℂ)^(p-1+1):=congrArg (fun k:ℕ=>(N:ℂ)^k) (by omega)
        _=_:=pow_succ _ _
  rw [K]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega)] <;>ring
 have Q:=congrArg Complex.re (tendsto_nhds_unique H B2)
 change realCoeff (k:=1) (singleShape p) (splitShape a)=_ at Q
 simpa [Complex.mul_re,c,d,mul_comm,mul_left_comm,mul_assoc] using Q

lemma split_leadNat{p:ℕ}(a:Split p):
 AdS5CFT4.Protected.Planar.leadingCount (rep (splitShape a)) (rep (splitShape a))=
 leftCharge a*rightCharge a*(if leftCharge a=rightCharge a then 2 else 1):=by
 let c:=leftCharge a
 let d:=rightCharge a
 have C:=left_pos a;have D:=right_pos a
 have T:=split_sum a
 change c+d=p at T
 rw [leading_self,rep_type,split_type]
 change (p-(cyclePart c+cyclePart d).sum).factorial*(cyclePart c+cyclePart d).prod *
  (∏j∈(cyclePart c+cyclePart d).toFinset,(Multiset.count j (cyclePart c+cyclePart d)).factorial)=c*d*(if c=d then 2 else 1)
 change 0<c at C
 change 0<d at D
 clear_value c d
 clear a
 subst p
 by_cases hc:2≤c
 · by_cases hd:2≤d
   · by_cases e:c=d
     · subst d;simp [cyclePart,hc,Multiset.singleton_add]
     · simp [cyclePart,hc,hd,Multiset.singleton_add,e,Ne.symm e] <;>ring
   · have E:d=1:=by omega
     subst d
     simp [cyclePart,hc,show c≠1 by omega]
 · have E:c=1:=by omega
   subst c
   by_cases hd:2≤d
   · simp [cyclePart,hd,show (1:ℕ)≠d by omega]
   · have E:d=1:=by omega
     subst d;norm_num [cyclePart]


theorem split_realLead{p:ℕ}(a:Split p):realLead (splitShape a)=
 (leftCharge a:ℝ)*(rightCharge a:ℝ)*(if leftCharge a=rightCharge a then 2 else 1):=by
 rw [realLead,shapeLead,Complex.natCast_re,split_leadNat]
 split_ifs <;>push_cast <;>ring

#print axioms every_double_shape_covered
#print axioms same_split_iff
#print axioms split_first_coeff
#print axioms split_realLead
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
