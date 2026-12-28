import AdS5CFT4.Protected.PlanarGenusSplitShape
import AdS5CFT4.Protected.PlanarRawGenusLimit
import AdS5CFT4.Protected.PlanarMonicGenus

/-! Evaluate the actual multiparticle subtraction at first genus.
 The first defect of a single cycle only reaches double traces;
 the two ordered splits are the same shape and equal charges
 carry the extra planar centralizer factor two. The finite fiber
 summation counts these multiplicities exactly, giving the
 closed all-charge monic first genus coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Finset Filter
open AdS5CFT4.Protected.ColorLoops (cycles)
open scoped Classical Topology
local instance genusMixFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusMixEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def orderedWeight{p:ℕ}(a:Split p):ℝ:=(p:ℝ)^2*(leftCharge a:ℝ)*(rightCharge a:ℝ)/2

def mixingWeight{p:ℕ}(i:Shape p):ℝ:=(realCoeff (k:=1) (singleShape p) i)^2/realLead i

lemma orderedWeight_symm{p:ℕ}(a:Split p):orderedWeight (complementCut a)=orderedWeight a:=by
 unfold orderedWeight;rw [complement_left,complement_right];ring

lemma split_fiber_weight{p:ℕ}(hp:2≤p)(a:Split p):
 (∑b:Split p,if splitShape b=splitShape a then orderedWeight b else 0)=mixingWeight (splitShape a):=by
 have L:0<(leftCharge a:ℝ):=by exact_mod_cast left_pos a
 have R:0<(rightCharge a:ℝ):=by exact_mod_cast right_pos a
 simp_rw [same_split_iff]
 unfold mixingWeight
 rw [split_first_coeff hp,split_realLead]
 by_cases E:leftCharge a=rightCharge a
 · have K:complementCut a=a:=cut_ext ((complement_left a).trans E.symm)
   simp_rw [K,or_self]
   rw [sum_eq_single a]
   · rw [if_pos rfl,if_pos E,orderedWeight]
     field_simp [L.ne',R.ne'] <;>ring
   · intro b hb hne;simp [hne]
   · simp
 · have K:a≠complementCut a:=by intro h;apply E;have F:=congrArg leftCharge h;simpa [complement_left] using F
   have H(b:Split p):(if b=a∨b=complementCut a then orderedWeight b else 0)=
    (if b=a then orderedWeight a else 0)+(if b=complementCut a then orderedWeight (complementCut a) else 0):=by
      by_cases h:b=a <;>by_cases g:b=complementCut a <;>simp_all
   simp_rw [H,sum_add_distrib]
   simp only [sum_ite_eq',mem_univ,if_true]
   rw [orderedWeight_symm,if_neg E,orderedWeight]
   field_simp [L.ne',R.ne'] <;>ring

lemma every_fiber_weight{p:ℕ}(hp:2≤p)(i:Shape p)(hi:i≠singleShape p):
 (∑b:Split p,if splitShape b=i then orderedWeight b else 0)=mixingWeight i:=by
 by_cases H:∃a:Split p,splitShape a=i
 · obtain ⟨a,rfl⟩:=H
   exact split_fiber_weight hp a
 · have Z(a:Split p):splitShape a≠i:=fun E=>H ⟨a,E⟩
   simp_rw [if_neg (Z _),sum_const_zero]
   have C:cycles (rep i)≠2:=fun h=>H (every_double_shape_covered p i h)
   rw [mixingWeight,first_coeff_nondouble_zero p hp i hi C,zero_pow (by decide:2≠0),zero_div]

theorem actual_mixing_sum_as_ordered(p:ℕ)(hp:2≤p):
 (∑i∈otherShapes p,mixingWeight i)=∑a:Split p,orderedWeight a:=by
 calc _=∑i∈otherShapes p,∑a:Split p,if splitShape a=i then orderedWeight a else 0:=by
          apply sum_congr rfl;intro i hi
          exact (every_fiber_weight hp i (mem_erase.mp hi).1).symm
      _=∑a:Split p,∑i∈otherShapes p,if splitShape a=i then orderedWeight a else 0:=sum_comm
      _=_:=by
          apply sum_congr rfl;intro a ha
          rw [sum_eq_single (splitShape a)]
          · simp
          · intro i hi hn;simp [Ne.symm hn]
          · intro H;exact (H (mem_erase.mpr ⟨split_ne_single hp a,mem_univ _⟩)).elim

lemma actual_ordered_sum(p:ℕ)(hp:2≤p):
 (∑a:Split p,orderedWeight a)=(p:ℝ)^3*((p:ℝ)-1)*((p:ℝ)+1)/12:=by
 have E:(∑a:Split p,orderedWeight a)=∑a∈(range p).erase 0,(p:ℝ)^2*(a:ℝ)*((p-a:ℕ):ℝ)/2:=by
  apply sum_bij (fun a _=>leftCharge a)
  · intro a ha;exact mem_erase.mpr ⟨(left_pos a).ne',mem_range.mpr (left_lt a)⟩
  · intro a ha b hb h;exact cut_ext h
  · intro a ha
    have H:=mem_erase.mp ha
    let b:Split p:=⟨⟨a,mem_range.mp H.2⟩,Nat.pos_of_ne_zero H.1⟩
    exact ⟨b,mem_univ _,rfl⟩
  · intro a ha;rfl
 have F:=congrArg Complex.re (AdS5CFT4.Protected.RawGenus.sum_remainder_coeff p (by omega))
 have G:(∑a∈(range p).erase 0,(a:ℝ)*((p-a:ℕ):ℝ)*(p:ℝ))=(p:ℝ)^2*((p:ℝ)-1)*((p:ℝ)+1)/6:=by
  rw [Complex.re_sum,show (p:ℂ)^2*((p:ℂ)-1)*((p:ℂ)+1)/6=(((p:ℝ)^2*((p:ℝ)-1)*((p:ℝ)+1)/6:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re] at F
  simpa [Complex.mul_re] using F
 rw [E]
 have H:(∑a∈(range p).erase 0,(p:ℝ)^2*(a:ℝ)*((p-a:ℕ):ℝ)/2)=(p:ℝ)/2*∑a∈(range p).erase 0,(a:ℝ)*((p-a:ℕ):ℝ)*(p:ℝ):=by
  rw [mul_sum];apply sum_congr rfl;intro a ha;ring
 rw [H,G]
 ring

theorem monic_genus_closed(p:ℕ)(hp:2≤p):
 genusMonic p=-(p:ℝ)^2*((p:ℝ)-1)*((p:ℝ)+1)*((p:ℝ)+2)/24:=by
 have E:=congrArg Complex.re (AdS5CFT4.Protected.RawGenus.raw_defect_two_closed p hp)
 change realCoeff (k:=2) (singleShape p) (singleShape p)=(AdS5CFT4.Protected.RawGenus.rawGenusCoeff p).re at E
 rw [AdS5CFT4.Protected.RawGenus.rawGenusCoeff,show (p:ℂ)^2*((p:ℂ)-1)*((p:ℂ)-2)*((p:ℂ)+1)/24=(((p:ℝ)^2*((p:ℝ)-1)*((p:ℝ)-2)*((p:ℝ)+1)/24:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re] at E
 unfold genusMonic
 change realCoeff (k:=2) (singleShape p) (singleShape p)-(∑i∈otherShapes p,mixingWeight i)=_
 rw [E,actual_mixing_sum_as_ordered p hp,actual_ordered_sum p hp]
 ring

theorem complete_relative_monic_genus(p:ℕ)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)^2*(AdS5CFT4.Protected.OneBridge.monicNorm N p/((p:ℝ)*(N:ℝ)^p)-1)) atTop
 (𝓝 (-(p:ℝ)*((p:ℝ)-1)*((p:ℝ)+1)*((p:ℝ)+2)/24)):=by
 have E:=actual_monic_genus_limit p hp
 rw [monic_genus_closed p hp] at E
 have H:=E.div_const (p:ℝ)
 have hP:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
 have G:-(p:ℝ)^2*((p:ℝ)-1)*((p:ℝ)+1)*((p:ℝ)+2)/24/(p:ℝ)=-(p:ℝ)*((p:ℝ)-1)*((p:ℝ)+1)*((p:ℝ)+2)/24:=by field_simp [hP] 
 rw [G] at H
 apply H.congr
 intro N
 by_cases H0:N=0
 · subst N;simp
 · have hN:(N:ℝ)^p≠0:=pow_ne_zero _ (by exact_mod_cast H0)
   field_simp [hP,hN] <;>ring

#print axioms actual_mixing_sum_as_ordered
#print axioms monic_genus_closed
#print axioms complete_relative_monic_genus
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
