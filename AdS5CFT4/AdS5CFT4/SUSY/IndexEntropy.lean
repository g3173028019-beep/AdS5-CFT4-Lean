import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
/-! # The constrained, complex three-charge/two-spin entropy function
This is the Legendre problem of the selected cubic index branch, not the
assertion that the gauge integral or microcanonical index is dominated by
this saddle. Use dimensionless chemical potentials and a general nonzero
sheet shift h. The opposite sheet is its complex conjugate for real charges.
The three electric charges and the two spins need not coincide.
Compare Choi–Kim–Kim–Nahmgoong, arXiv:1810.12067, sec. 2. -/
open Complex Filter
noncomputable section
namespace AdS5CFT4.SUSY.IndexEntropy
structure Chem where
  x:ℂ
  y:ℂ
  z:ℂ
  u:ℂ
  v:ℂ
@[ext] structure Charges where
  a:ℂ
  b:ℂ
  c:ℂ
  j:ℂ
  k:ℂ
def sheet(d:Chem):=d.x+d.y+d.z-d.u-d.v
def free(A:ℂ)(d:Chem):=A*d.x*d.y*d.z/(d.u*d.v)
def work(q:Charges)(d:Chem):=q.a*d.x+q.b*d.y+q.c*d.z+q.j*d.u+q.k*d.v
def grand(A:ℂ)(q:Charges)(d:Chem):=free A d+work q d
def move(d v:Chem)(t:ℂ):Chem:=⟨d.x+t*v.x,d.y+t*v.y,d.z+t*v.z,d.u+t*v.u,d.v+t*v.v⟩
def grad(A:ℂ)(q:Charges)(d:Chem):Charges:=
  let F:=free A d
  ⟨F/d.x+q.a,F/d.y+q.b,F/d.z+q.c,-F/d.u+q.j,-F/d.v+q.k⟩
structure Regular(d:Chem):Prop where
  x:d.x≠0
  y:d.y≠0
  z:d.z≠0
  u:d.u≠0
  v:d.v≠0

theorem directional(A:ℂ)(q:Charges)(d v:Chem)(ok:Regular d):
    HasDerivAt (fun t↦grand A q (move d v t)) (work (grad A q d) v) 0:=by
  have h (a v:ℂ): HasDerivAt (fun t:ℂ↦a+t*v) v 0 :=by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const v).const_add a
  let f:=fun t:ℂ↦move d v t
  have H:=((((h d.x v.x).const_mul A).mul (h d.y v.y)).mul (h d.z v.z)).div ((h d.u v.u).mul (h d.v v.v)) (by simpa using mul_ne_zero ok.u ok.v)
  have W:=(((((h d.x v.x).const_mul q.a).add ((h d.y v.y).const_mul q.b)).add ((h d.z v.z).const_mul q.c)).add ((h d.u v.u).const_mul q.j)).add ((h d.v v.v).const_mul q.k)
  convert! H.add W using 1
  simp [work,grad,free];field_simp [ok.x,ok.y,ok.z,ok.u,ok.v];ring
def normal(L:ℂ):Charges:=⟨L,L,L,-L,-L⟩
def critical(A:ℂ)(q:Charges)(d:Chem)(L:ℂ):Prop:=grad A q d=normal L
theorem stationary(A:ℂ)(q:Charges)(d v:Chem)(ok:Regular d)(L:ℂ)(s:critical A q d L)(t:sheet v=0):
    HasDerivAt (fun r↦grand A q (move d v r)) 0 0:=by
  have H:=directional A q d v ok;rw [show grad A q d=normal L from s] at H
  convert H using 1;unfold work normal;dsimp;unfold sheet at t;linear_combination -L*t
def cubic(A:ℂ)(q:Charges)(L:ℂ):=(q.a-L)*(q.b-L)*(q.c-L)+A*(q.j+L)*(q.k+L)
theorem shell {A L:ℂ}{q:Charges}{d:Chem}(ok:Regular d)(s:critical A q d L):
    grand A q d=L*sheet d:=by
  have T:=congrArg (fun k=>work k d) s
  change work (grad A q d) d=work (normal L) d at T
  simp only [work,grad,normal,add_mul,div_mul_cancel₀ _ ok.x,div_mul_cancel₀ _ ok.y,
    div_mul_cancel₀ _ ok.z,div_mul_cancel₀ _ ok.u,div_mul_cancel₀ _ ok.v] at T
  unfold grand work sheet;linear_combination (norm:=ring_nf) T
def invs(q:Charges)(L:ℂ):Chem:=⟨(L-q.a)⁻¹,(L-q.b)⁻¹,(L-q.c)⁻¹,(q.j+L)⁻¹,(q.k+L)⁻¹⟩
def scale(t:ℂ)(d:Chem):Chem:=⟨t*d.x,t*d.y,t*d.z,t*d.u,t*d.v⟩
theorem chemistry {A L h:ℂ}{q:Charges}(root:cubic A q L=0)(rr:Regular (invs q L))
    (hs:sheet (invs q L)≠0)(hh:h≠0):
    let t:=h/sheet (invs q L)
    let d:=scale t (invs q L)
    Regular d ∧ sheet d=h ∧ free A d=t ∧ critical A q d L ∧ grand A q d=L*h:=by
  dsimp only
  let t:=h/sheet (invs q L)
  let d:=scale t (invs q L)
  have T:t≠0:=div_ne_zero hh hs
  have D:Regular d:=⟨mul_ne_zero T rr.x,mul_ne_zero T rr.y,mul_ne_zero T rr.z,mul_ne_zero T rr.u,mul_ne_zero T rr.v⟩
  have S:sheet d=h:=by
    change sheet (scale t (invs q L))=h
    rw [show sheet (scale t (invs q L))=t*sheet (invs q L) by simp [sheet,scale];ring]
    exact div_mul_cancel₀ h hs
  have X:L-q.a≠0:=by simpa [invs] using rr.x
  have Y:L-q.b≠0:=by simpa [invs] using rr.y
  have Z:L-q.c≠0:=by simpa [invs] using rr.z
  have U:q.j+L≠0:=by simpa [invs] using rr.u
  have V:q.k+L≠0:=by simpa [invs] using rr.v
  have F:free A d=t:=by
    unfold cubic at root;dsimp [free,d,scale,invs]
    field_simp [T,X,Y,Z,U,V];linear_combination (norm:=ring_nf) root
  have C:critical A q d L:=by
    change grad A q d=normal L
    have reduce (K:ℂ)(N:K≠0):t/(t*K⁻¹)=K:=by field_simp [T,N]
    apply Charges.ext
    · change free A d/(t*(L-q.a)⁻¹)+q.a=L;rw [F,reduce _ X];ring
    · change free A d/(t*(L-q.b)⁻¹)+q.b=L;rw [F,reduce _ Y];ring
    · change free A d/(t*(L-q.c)⁻¹)+q.c=L;rw [F,reduce _ Z];ring
    · change -free A d/(t*(q.j+L)⁻¹)+q.j= -L;rw [F,neg_div,reduce _ U];ring
    · change -free A d/(t*(q.k+L)⁻¹)+q.k= -L;rw [F,neg_div,reduce _ V];ring
  exact ⟨D,S,F,C,(shell D C).trans (by rw [S])⟩
#print axioms directional
#print axioms chemistry
end AdS5CFT4.SUSY.IndexEntropy
