import AdS5CFT4.SUSY.CuspGramClifford

/-! The matching Gram condition is sufficient algebraically:
orthogonalize the two external and two internal vectors using
their SAME measured real Gram coefficient. Treat the endpoints
where the two tangent vectors are parallel/antiparallel exactly,
not by division by a vanishing sine. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.WilsonCusp
open IIBSpin EuInstanton
open ZaremboCalibration (dot dot_comm dot_add dot_sub dot_smul dot_sub_right dot_smul_right dot_nonneg dot_zero)

structure Data where
 t:X
 u:X
 n:X
 m:X
 ht:supported true t
 hu:supported true u
 hn:supported false n
 hm:supported false m
 ut:dot t t=1
 uu:dot u u=1
 un:dot n n=1
 um:dot m m=1

def d(p:Data):ℝ:=dot p.t p.u
def matchGram(p:Data):Prop:=dot p.n p.m=d p
def residual(x y:X)(d:ℝ):X:=y-d • x
lemma residual_dot {x y:X}(hx:dot x x=1)(d:ℝ)(h:dot x y=d):
 dot x (residual x y d)=0:=by rw [residual,dot_sub_right,dot_smul_right,h,hx,mul_one,sub_self]
lemma residual_norm {x y:X}(hx:dot x x=1)(hy:dot y y=1)(d:ℝ)(h:dot x y=d):
 dot (residual x y d) (residual x y d)=1-d^2:=by
 rw [residual,dot_sub,dot_sub_right,dot_sub_right]
 simp only [dot_smul,dot_smul_right]
 rw [dot_comm y x,h,hx,hy]
 ring
lemma d_sq_le(p:Data):d p^2≤1:=by
 have E:=residual_norm p.ut p.uu (d p) rfl
 have H:=dot_nonneg (residual p.t p.u (d p))
 linarith
lemma supported_residual {x y:X}{b:Bool}(hx:supported b x)(hy:supported b y)(d:ℝ):
 supported b (residual x y d):=by
 intro i hi
 simp [residual,hx i hi,hy i hi]
lemma supported_scale {x:X}{b:Bool}(hx:supported b x)(a:ℝ):supported b (a • x):=by
 intro i h;simp [hx i h]

def adapted(x y:X)(d:ℝ):X:=(Real.sqrt (1-d^2))⁻¹ • residual x y d
lemma adapted_norm {x y:X}(hx:dot x x=1)(hy:dot y y=1){d:ℝ}(hd:dot x y=d)(h:d^2<1):
 dot (adapted x y d) (adapted x y d)=1:=by
 have P:0<1-d^2:=sub_pos.mpr h
 have S:0<Real.sqrt (1-d^2):=Real.sqrt_pos.2 P
 rw [adapted,dot_smul,dot_smul_right,residual_norm hx hy d hd]
 have E:=Real.sq_sqrt P.le
 field_simp [S.ne']
 nlinarith
lemma adapted_dot {x y:X}(hx:dot x x=1){d:ℝ}(hd:dot x y=d):dot x (adapted x y d)=0:=by
 rw [adapted,dot_smul_right,residual_dot hx d hd,mul_zero]
lemma adapted_supported {x y:X}{b:Bool}(hx:supported b x)(hy:supported b y)(d:ℝ):
 supported b (adapted x y d):=supported_scale (supported_residual hx hy d) _
lemma parallel {x y:X}(hx:dot x x=1)(hy:dot y y=1){d:ℝ}(hd:dot x y=d)(h:d^2=1):
 y=d • x:=by
 apply sub_eq_zero.mp
 apply (dot_zero _).mp
 rw [show y-d • x=residual x y d from rfl,residual_norm hx hy d hd,h,sub_self]

def u'(p:Data):X:=adapted p.t p.u (d p)
def m'(p:Data):X:=adapted p.n p.m (d p)
lemma u'_supported(p:Data):supported true (u' p):=adapted_supported p.ht p.hu _
lemma m'_supported(p:Data):supported false (m' p):=adapted_supported p.hn p.hm _
lemma u'_unit(p:Data)(h:d p^2<1):dot (u' p) (u' p)=1:=adapted_norm p.ut p.uu rfl h
lemma m'_unit(p:Data)(hm:matchGram p)(h:d p^2<1):dot (m' p) (m' p)=1:=adapted_norm p.un p.um hm h
lemma tu'_orth(p:Data):dot p.t (u' p)=0:=adapted_dot p.ut rfl
lemma nm'_orth(p:Data)(hm:matchGram p):dot p.n (m' p)=0:=adapted_dot p.un hm

lemma parallel_gates(p:Data)(hm:matchGram p)(h:d p^2=1):
 gate p.u p.m=(d p:ℂ) • gate p.t p.n:=by
 rw [parallel p.ut p.uu (d:=d p) rfl h,parallel p.un p.um hm h,gate_scale]

def common(p:Data):Submodule ℂ V where
 carrier:={v|chirality*ᵥ v=v ∧ gate p.t p.n*ᵥ v=0 ∧ gate p.u p.m*ᵥ v=0}
 zero_mem':=by simp
 add_mem':=by
  intro v w hv hw
  change (chirality*ᵥ v=v ∧ gate p.t p.n*ᵥ v=0 ∧ gate p.u p.m*ᵥ v=0) at hv
  change (chirality*ᵥ w=w ∧ gate p.t p.n*ᵥ w=0 ∧ gate p.u p.m*ᵥ w=0) at hw
  change (chirality*ᵥ (v+w)=v+w ∧ gate p.t p.n*ᵥ (v+w)=0 ∧ gate p.u p.m*ᵥ (v+w)=0)
  simp [Matrix.mulVec_add,hv.1,hv.2.1,hv.2.2,hw.1,hw.2.1,hw.2.2]
 smul_mem':=by
  intro c v hv
  change (chirality*ᵥ v=v ∧ gate p.t p.n*ᵥ v=0 ∧ gate p.u p.m*ᵥ v=0) at hv
  change (chirality*ᵥ (c • v)=c • v ∧ gate p.t p.n*ᵥ (c • v)=0 ∧ gate p.u p.m*ᵥ (c • v)=0)
  simp [Matrix.mulVec_smul,hv.1,hv.2.1,hv.2.2]
theorem parallel_common_iff(p:Data)(hm:matchGram p)(h:d p^2=1)(v:V):
 v∈common p↔chirality*ᵥ v=v∧gate p.t p.n*ᵥ v=0:=by
 change (chirality*ᵥ v=v∧gate p.t p.n*ᵥ v=0∧gate p.u p.m*ᵥ v=0)↔_
 rw [parallel_gates p hm h,Matrix.smul_mulVec]
 constructor
 · rintro ⟨A,B,C⟩;exact ⟨A,B⟩
 · rintro ⟨A,B⟩;exact ⟨A,B,by rw [B,smul_zero]⟩
theorem independent_common_iff(p:Data)(h:d p^2<1)(v:V):
 v∈common p↔chirality*ᵥ v=v ∧ gate p.t p.n*ᵥ v=0 ∧ gate (u' p) (m' p)*ᵥ v=0:=by
 have S:Real.sqrt (1-d p^2)≠0:=(Real.sqrt_pos.2 (sub_pos.mpr h)).ne'
 have E:gate (u' p) (m' p)=(↑((Real.sqrt (1-d p^2))⁻¹):ℂ) •
     (gate p.u p.m-(d p:ℂ) • gate p.t p.n):=by
  unfold u' m' adapted residual
  rw [gate_scale,gate_sub,gate_scale]
 change (chirality*ᵥ v=v∧gate p.t p.n*ᵥ v=0∧gate p.u p.m*ᵥ v=0)↔_
 rw [E,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec]
 constructor
 · rintro ⟨A,B,C⟩
   exact ⟨A,B,by rw [B,C,smul_zero,sub_zero,smul_zero]⟩
 · rintro ⟨A,B,C⟩
   rw [B,smul_zero,sub_zero] at C
   have F:(↑((Real.sqrt (1-d p^2))⁻¹):ℂ)≠0:=by exact_mod_cast inv_ne_zero S
   exact ⟨A,B,(smul_eq_zero.mp C).resolve_left F⟩

#print axioms d_sq_le
#print axioms adapted_norm
#print axioms parallel_gates
#print axioms parallel_common_iff
#print axioms independent_common_iff
end AdS5CFT4.SUSY.WilsonCusp
