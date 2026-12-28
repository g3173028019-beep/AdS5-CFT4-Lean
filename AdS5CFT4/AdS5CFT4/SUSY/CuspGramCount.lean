import AdS5CFT4.SUSY.CuspGramProjection

/-! Complete universal Poincaré seed count for the physical
two-ray generalized Wilson cusp with arbitrary independent
external and scalar unit polarizations. Matching dot products
give four positive complex Weyl parameters in the independent
case, eight when both gates are dependent, and zero otherwise.
This does not infer all-coupling cusp anomalous dimensions,
nor the extra conformal charges of specific ray geometries. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.WilsonCusp
open IIBSpin EuInstanton
open ZaremboCalibration (dot dot_comm)
open DGRT (trace_anti C_sq)

def A(p:Data):M32:=plane p.t p.n
def B(p:Data):M32:=plane (u' p) (m' p)
lemma Asq(p:Data):A p*A p=1:=plane_sq p.ut p.un (cross_dot p.ht p.hn)
lemma Bsq(p:Data)(hm:matchGram p)(h:d p^2<1):B p*B p=1:=
 plane_sq (u'_unit p h) (m'_unit p hm h) (cross_dot (u'_supported p) (m'_supported p))
lemma CA(p:Data):chirality*A p=A p*chirality:=chir_plane _ _
lemma CB(p:Data):chirality*B p=B p*chirality:=chir_plane _ _
lemma AB(p:Data)(hm:matchGram p):A p*B p=B p*A p:=
 plane_comm (tu'_orth p) (by rw [dot_comm];exact cross_dot (u'_supported p) p.hn)
   (cross_dot p.ht (m'_supported p)) (nm'_orth p hm)

lemma trace_A(p:Data):Matrix.trace (A p)=0:=trace_plane p.ut (cross_dot p.ht p.hn)
lemma trace_B(p:Data)(h:d p^2<1):Matrix.trace (B p)=0:=
 trace_plane (u'_unit p h) (cross_dot (u'_supported p) (m'_supported p))
lemma trace_CA(p:Data):Matrix.trace (chirality*A p)=0:=trace_chir_plane _ _
lemma trace_CB(p:Data):Matrix.trace (chirality*B p)=0:=trace_chir_plane _ _
lemma trace_AB(p:Data):Matrix.trace (A p*B p)=0:=by
 apply trace_anti
 · rw [slash_sq,p.ut,Complex.ofReal_one,one_smul]
 · have E:slash p.t*A p= -(A p*slash p.t):=slash_plane_flip p.ut (cross_dot p.ht p.hn)
   have F:slash p.t*B p=B p*slash p.t:=slash_plane_comm (tu'_orth p) (cross_dot p.ht (m'_supported p))
   rw [←mul_assoc,E,neg_mul,mul_assoc,F,←mul_assoc]
lemma trace_CAB(p:Data):Matrix.trace (chirality*A p*B p)=0:=by
 obtain ⟨w,hw,ho⟩:=spare ![p.t,p.n,u' p,m' p]
 have E:slash w*A p=A p*slash w:=slash_plane_comm (ho 0) (ho 1)
 have F:slash w*B p=B p*slash w:=slash_plane_comm (ho 2) (ho 3)
 apply trace_anti
 · rw [slash_sq,hw,Complex.ofReal_one,one_smul]
 · calc
    _=(slash w*chirality)*A p*B p:=by noncomm_ring
    _= -(chirality*(slash w*A p)*B p):=by
     rw [show slash w*chirality= -(chirality*slash w) by rw [slash_chiral,neg_neg]];noncomm_ring
    _= -(chirality*A p*(slash w*B p)):=by rw [E];noncomm_ring
    _=_:=by rw [F];noncomm_ring
lemma project_trace_independent(p:Data)(h:d p^2<1):Matrix.trace (project (A p) (B p))=4:=by
 rw [project_trace,trace_chir,trace_A,trace_B p h,trace_CA,trace_CB,trace_AB,trace_CAB]
 norm_num [Matrix.trace_one,S32,S16]
lemma project_trace_parallel(p:Data):Matrix.trace (project (A p) 1)=8:=by
 rw [project_trace,mul_one,mul_one,mul_one,trace_chir,trace_A,trace_CA]
 norm_num [Matrix.trace_one,S32,S16]

lemma independent_fixed(p:Data)(h:d p^2<1):common p=fixedSpace (A p) (B p):=by
 ext v
 rw [independent_common_iff p h,fix_mem,gate_iff_fixed p.ut,gate_iff_fixed (u'_unit p h)]
 rfl
lemma parallel_fixed(p:Data)(hm:matchGram p)(h:d p^2=1):common p=fixedSpace (A p) 1:=by
 ext v
 rw [parallel_common_iff p hm h,fix_mem,gate_iff_fixed p.ut,Matrix.one_mulVec]
 simp [A]

theorem rank_independent(p:Data)(hm:matchGram p)(h:d p^2<1):Module.finrank ℂ (common p)=4:=by
 rw [independent_fixed p h]
 have E:=fixed_rank (Asq p) (Bsq p hm h) (CA p) (CB p) (AB p hm)
 rw [project_trace_independent p h] at E
 exact_mod_cast E
theorem rank_parallel(p:Data)(hm:matchGram p)(h:d p^2=1):Module.finrank ℂ (common p)=8:=by
 rw [parallel_fixed p hm h]
 have E:=fixed_rank (Asq p) (show (1:M32)*1=1 by simp) (CA p) (show chirality*1=1*chirality by simp)
   (show A p*1=1*A p by simp)
 rw [project_trace_parallel] at E
 exact_mod_cast E
theorem mismatch_eq_bot(p:Data)(hm:¬matchGram p):common p=⊥:=by
 ext v
 rw [Submodule.mem_bot]
 constructor
 · intro E
   by_contra h
   change (chirality*ᵥ v=v∧gate p.t p.n*ᵥ v=0∧gate p.u p.m*ᵥ v=0) at E
   exact hm (common_necessary p.ht p.hu p.hn p.hm h E.2.1 E.2.2).symm
 · rintro rfl;exact (common p).zero_mem

theorem common_nonzero_iff(p:Data):(∃v∈common p,v≠0)↔matchGram p:=by
 constructor
 · rintro ⟨v,hv,h⟩
   change (_∧gate p.t p.n*ᵥ v=0∧gate p.u p.m*ᵥ v=0) at hv
   exact (common_necessary p.ht p.hu p.hn p.hm h hv.2.1 hv.2.2).symm
 · intro hm
   by_contra! H
   have E:common p=⊥:=by ext v;rw [Submodule.mem_bot];exact ⟨H v,by rintro rfl;exact (common p).zero_mem⟩
   rcases lt_or_eq_of_le (d_sq_le p) with h|h
   · have F:=rank_independent p hm h
     rw [E,finrank_bot] at F
     norm_num at F
   · have F:=rank_parallel p hm h
     rw [E,finrank_bot] at F
     norm_num at F
#print axioms rank_independent
#print axioms rank_parallel
#print axioms mismatch_eq_bot
#print axioms common_nonzero_iff
end AdS5CFT4.SUSY.WilsonCusp
