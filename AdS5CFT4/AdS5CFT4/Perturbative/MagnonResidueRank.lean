import AdS5CFT4.Perturbative.MagnonIntertwinerReverse
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Actual image rank at a shortening degeneration of the two-body matrix.
There are three symmetric fermion coordinates, four paired mixed
coordinates, and one antisymmetric singlet coordinate. We prove this by
explicit image projection, reconstruction and independent preimages,
not by counting labels. This applies to the indicated algebraic pole
degeneration in complex momentum; selecting the physical string-sheet
bound state remains separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
abbrev Packet := (Fin 3 → ℂ) × (((Bool × Bool) → ℂ) × ℂ)
def symEntry (q:Fin 3→ℂ) (i j:Bool):ℂ:=if i=j then if i then q 2 else q 0 else q 1
def project (w:Tensor):Packet:=
  ( ![w (true,false) (true,false),(w (true,false) (true,true)+w (true,true) (true,false))/2,w (true,true) (true,true)],
    (fun ij=>w (false,ij.1) (true,ij.2)),(w (true,false) (true,true)-w (true,true) (true,false))/2 )
def embed (r:Channels) (q:Packet) (x y:Ix):ℂ:=
  if x.1 then
    if y.1 then symEntry q.1 x.2 y.2+eps x.2 y.2*q.2.2
    else (r.h/r.g)*q.2.1 (y.2,x.2)
  else
    if y.1 then q.2.1 (x.2,y.2)
    else ((r.a-r.b)/(2*r.c))*eps x.2 y.2*q.2.2
def preimage (r:Channels) (q:Packet) (x y:Ix):ℂ:=
  if x.1 then
    if y.1 then symEntry q.1 x.2 y.2/(r.d+r.e)
    else 0
  else
    if y.1 then q.2.1 (x.2,y.2)/r.g
    else eps x.2 y.2*q.2.2/(2*r.c)
theorem project_embed (r:Channels) (q:Packet):project (embed r q)=q:=by
  rcases q with ⟨s,m,a⟩
  apply Prod.ext
  · funext i;fin_cases i <;>simp [project,embed,symEntry,eps,sg] <;>ring
  · apply Prod.ext
    · funext ij;rcases ij with ⟨i,j⟩;simp [project,embed]
    · simp [project,embed,symEntry,eps,sg] <;>ring
theorem mixed_ratio (r:Channels) (G:r.g≠0) (D:r.g*r.l-r.k*r.h=0) (x y:ℂ):
    r.h*x+r.l*y=(r.h/r.g)*(r.g*x+r.k*y):=by
  field_simp [G];linear_combination y*D
theorem singlet_ratio (r:Channels) (C:r.c≠0) (B:r.a+r.b=0)
    (D:(r.a-r.b)*(r.d-r.e)-4*r.f*r.c=0) (p q e f:ℂ):
    r.a*p+r.b*q+r.f*(e-f)=
      ((r.a-r.b)/(2*r.c))*((r.d*e+r.e*f+r.c*(p-q)-(r.d*f+r.e*e+r.c*(q-p)))/2):=by
  field_simp [C]
  linear_combination 2*r.c*(p+q)*B-(e-f)*D
theorem image_packet (r:Channels) (C:r.c≠0) (G:r.g≠0)
    (A:r.a+r.b=0) (M:r.g*r.l-r.k*r.h=0)
    (D:(r.a-r.b)*(r.d-r.e)-4*r.f*r.c=0) (w:Tensor):
    embed r (project (scatter r w))=scatter r w:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j
  all_goals simp [project,embed,scatter,symEntry,eps,sg]
  case false.false.false.false => linear_combination -(w (false,false) (false,false))*A
  case false.true.false.true => linear_combination -(w (false,true) (false,true))*A
  case false.false.false.true =>
    symm
    convert singlet_ratio r C A D (w (false,false) (false,true)) (w (false,true) (false,false)) (w (true,false) (true,true)) (w (true,true) (true,false)) using 1 <;>ring
  case false.true.false.false =>
    symm
    convert singlet_ratio r C A D (w (false,true) (false,false)) (w (false,false) (false,true)) (w (true,true) (true,false)) (w (true,false) (true,true)) using 1 <;>ring
  case true.false.false.false =>
    symm;convert mixed_ratio r G M (w (false,false) (true,false)) (w (true,false) (false,false)) using 1 <;>ring
  case true.false.false.true =>
    symm;convert mixed_ratio r G M (w (false,true) (true,false)) (w (true,false) (false,true)) using 1 <;>ring
  case true.true.false.false =>
    symm;convert mixed_ratio r G M (w (false,false) (true,true)) (w (true,true) (false,false)) using 1 <;>ring
  case true.true.false.true =>
    symm;convert mixed_ratio r G M (w (false,true) (true,true)) (w (true,true) (false,true)) using 1 <;>ring
  all_goals ring
theorem realize_packet (r:Channels) (C:r.c≠0) (G:r.g≠0) (S:r.d+r.e≠0) (q:Packet):
    scatter r (preimage r q)=embed r q:=by
  rcases q with ⟨s,m,a⟩;funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases i <;>cases q <;>cases j <;>simp [scatter,preimage,embed,symEntry,eps,sg] <;>
    field_simp [C,G,S] <;>ring
def scatterLinear (r:Channels):Tensor→ₗ[ℂ]Tensor where
  toFun:=scatter r
  map_add' x y:=by funext i j;rcases i with ⟨p,a⟩;rcases j with ⟨q,b⟩;cases p <;>cases q <;>simp [scatter,Pi.add_apply] <;>ring
  map_smul' z x:=by funext i j;rcases i with ⟨p,a⟩;rcases j with ⟨q,b⟩;cases p <;>cases q <;>simp [scatter,Pi.smul_apply,smul_eq_mul] <;>ring
def embedLinear (r:Channels):Packet→ₗ[ℂ]Tensor where
  toFun:=embed r
  map_add' x y:=by funext i j;rcases i with ⟨p,a⟩;rcases j with ⟨q,b⟩;cases p <;>cases q <;>cases a <;>cases b <;>simp [embed,symEntry,Pi.add_apply] <;>ring
  map_smul' z x:=by funext i j;rcases i with ⟨p,a⟩;rcases j with ⟨q,b⟩;cases p <;>cases q <;>cases a <;>cases b <;>simp [embed,symEntry,Pi.smul_apply,smul_eq_mul] <;>ring
theorem image_rank_eight (r:Channels) (C:r.c≠0) (G:r.g≠0) (S:r.d+r.e≠0)
    (A:r.a+r.b=0) (M:r.g*r.l-r.k*r.h=0)
    (D:(r.a-r.b)*(r.d-r.e)-4*r.f*r.c=0):
    Module.finrank ℂ (LinearMap.range (scatterLinear r))=8:=by
  have E:LinearMap.range (scatterLinear r)=LinearMap.range (embedLinear r):=by
    apply le_antisymm
    · rintro w ⟨v,rfl⟩
      exact ⟨project (scatter r v),image_packet _ C G A M D _⟩
    · rintro q ⟨p,rfl⟩
      exact ⟨preimage r p,realize_packet _ C G S _⟩
  have I:Function.Injective (embedLinear r):=by
    intro x y H
    have K:=congrArg project H
    change project (embed r x)=project (embed r y) at K
    simpa only [project_embed] using K
  rw [E,LinearMap.finrank_range_of_inj I]
  norm_num [Packet,Module.finrank_prod,Module.finrank_pi]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.image_rank_eight
