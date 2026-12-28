import AdS5CFT4.SUSY.EuclideanD3FluxClifford
/-! Source: Minasian–Prins–Triendl arXiv:1707.07002v2
Eq.(2.3),(2.7),(3.1), positive Euclidean orientation. In the
orthonormal selected flat four-plane, F=f(e^0e^1+e^2e^3).
The l=0,1,2 contributions in the physical kappa formula are
i H P1, i f (U+V) P2, i f² P1, respectively, where
P1 exchanges the doublet with opposite signs and P2 with
equal signs. The independent DBI determinant for these flux
blocks is (1+f²)^2 (Moduli.TorusD3DBI); its positive root
is 1+f². Unfluxed D3 and D(-1) are the corresponding
zero-flux Euclidean orientation projectors. We keep both
positive-chirality spinors independent over C. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuD3
open Latitude

abbrev Pair:=V16×V16
def nrm(f:ℝ):ℂ:=1+(f:ℂ)^2
lemma nrm_ne(f:ℝ):nrm f≠0:=by
 unfold nrm
 have E:(0:ℝ)<1+f^2:=by positivity
 exact_mod_cast E.ne'
def plus(f:ℝ)(u:V16):V16:=pureH u+(f:ℂ)^2 • u+(f:ℂ) • jOp u
def minus(f:ℝ)(u:V16):V16:=pureH u+(f:ℂ)^2 • u-(f:ℂ) • jOp u
def rot(u:V16):V16:=(-Complex.I) • u
def back(u:V16):V16:=Complex.I • u
lemma back_rot(u:V16):back (rot u)=u:=by simp [back,rot,smul_smul,Complex.I_mul_I]
lemma rot_back(u:V16):rot (back u)=u:=by simp [back,rot,smul_smul,Complex.I_mul_I]
lemma rot_inj:Function.Injective rot:=by
 intro u v E
 simpa only [back_rot] using congrArg back E
lemma back_rot_scale(a:ℂ)(u:V16):back (a • rot u)=a • u:=by
 rw [show back (a • rot u)=a • back (rot u) by unfold back;module,back_rot]
lemma rot_scale(a:ℂ)(u:V16):rot (a • u)=a • rot u:=by unfold rot;module
lemma plus_rot(f:ℝ)(u:V16):plus f (rot u)=rot (plus f u):=by
 unfold plus rot
 rw [map_smul,map_smul];module

def bare(e:Pair):Pair:=(back (pureH e.2),rot (pureH e.1))
def instanton(e:Pair):Pair:=(back e.2,rot e.1)
def fluxKappa(f:ℝ)(e:Pair):Pair:=((nrm f)⁻¹ • back (plus f e.2),
  (nrm f)⁻¹ • rot (minus f e.1))
lemma normalize_iff{a:ℂ}(an:a≠0)(x y:V16):a⁻¹ • x=y↔x=a • y:=by
 constructor
 · intro h
   have E:=congrArg (fun w:V16=>a • w) h
   simpa only [smul_smul,mul_inv_cancel₀ an,one_smul] using E
 · intro h;rw [h,smul_smul,inv_mul_cancel₀ an,one_smul]
lemma instanton_iff(u v:V16):instanton (u,v)=(u,v)↔v=rot u:=by
 constructor
 · intro h;exact (congrArg Prod.snd h).symm
 · intro h;subst v;apply Prod.ext;exact back_rot u;rfl
lemma bare_iff(u v:V16):bare (u,v)=(u,v)↔v=rot (pureH u):=by
 constructor
 · intro h;exact (congrArg Prod.snd h).symm
 · intro h;subst v;apply Prod.ext
   · change back (pureH (rot (pureH u)))=u
     rw [show pureH (rot (pureH u))=rot (pureH (pureH u)) by unfold rot;rw [map_smul],pureH2,back_rot]
   · rfl
lemma flux_iff(f:ℝ)(u v:V16):fluxKappa f (u,v)=(u,v)↔
 back (plus f v)=nrm f • u ∧ rot (minus f u)=nrm f • v:=by
 constructor
 · intro H
   exact ⟨(normalize_iff (nrm_ne f) _ _).mp (congrArg Prod.fst H),
     (normalize_iff (nrm_ne f) _ _).mp (congrArg Prod.snd H)⟩
 · rintro ⟨L,R⟩
   apply Prod.ext
   · exact (normalize_iff (nrm_ne f) _ _).mpr L
   · exact (normalize_iff (nrm_ne f) _ _).mpr R
lemma flux_point_read(f:ℝ)(u:V16):fluxKappa f (u,rot u)=(u,rot u)↔
 plus f u=nrm f • u ∧ minus f u=nrm f • u:=by
 rw [flux_iff,plus_rot,back_rot,←rot_scale]
 exact ⟨fun ⟨h,k⟩=>⟨h,rot_inj k⟩,fun ⟨h,k⟩=>⟨h,congrArg rot k⟩⟩
lemma actual_common_point(f:ℝ)(u v:V16):
 (instanton (u,v)=(u,v) ∧ fluxKappa f (u,v)=(u,v))↔pureH u=u ∧ v=rot u:=by
 rw [instanton_iff]
 constructor
 · rintro ⟨rfl,h⟩
   obtain ⟨p,m⟩:=(flux_point_read f u).mp h
   have E:(2:ℂ) • (pureH u-u)=0:=by
    calc
     _=plus f u+minus f u-(nrm f • u+nrm f • u):=by unfold plus minus nrm;module
     _=0:=by rw [p,m,sub_self]
   exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp E).resolve_left (by norm_num)),rfl⟩
 · rintro ⟨H,rfl⟩
   have J: jOp u=0:=(j_kernel u).mpr H
   refine ⟨rfl,(flux_point_read f u).mpr ⟨?_,?_⟩⟩ <;>simp only [plus,minus,nrm] <;>rw [H,J,smul_zero] <;>module

lemma flux_bare_read(f:ℝ)(u:V16):fluxKappa f (u,rot (pureH u))=(u,rot (pureH u))↔
 plus f (pureH u)=nrm f • u ∧ minus f u=nrm f • pureH u:=by
 rw [flux_iff,plus_rot,back_rot,←rot_scale]
 exact ⟨fun ⟨h,k⟩=>⟨h,rot_inj k⟩,fun ⟨h,k⟩=>⟨h,congrArg rot k⟩⟩
theorem actual_common_bare{f:ℝ}(hn:f≠0)(u v:V16):
 (bare (u,v)=(u,v) ∧ fluxKappa f (u,v)=(u,v))↔pureH u=u ∧ v=rot u:=by
 rw [bare_iff]
 constructor
 · rintro ⟨rfl,h⟩
   obtain ⟨p,m⟩:=(flux_bare_read f u).mp h
   have E:(2*(f:ℂ)^2) • (pureH u-u)=0:=by
    calc
     _=(plus f (pureH u)-nrm f • u)-(minus f u-nrm f • pureH u):=by
       unfold plus minus nrm
       rw [pureH2,jH]
       module
     _=0:=by rw [p,m,sub_self,sub_self,sub_zero]
   have nz:2*(f:ℂ)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast hn))
   have G:=sub_eq_zero.mp ((smul_eq_zero.mp E).resolve_left nz)
   exact ⟨G,congrArg rot G⟩
 · rintro ⟨H,rfl⟩
   exact ⟨congrArg rot H.symm,(actual_common_point f u (rot u)).mpr ⟨H,rfl⟩ |>.2⟩

#print axioms actual_common_point
#print axioms actual_common_bare
end AdS5CFT4.SUSY.IIBSpin.EuD3
