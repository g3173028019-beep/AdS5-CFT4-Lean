import AdS5CFT4.SUSY.RankHardFlavor
import AdS5CFT4.SUSY.RankHardSpinDot
/-! Actual action of the four physical flavour matrices on arbitrary
colour-valued fields. Intertwine the literal original hard operator,
not just its coefficient matrix, with two spin-orbit doublets.
The unnormalised U0 has inverse U0†/2. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
abbrev Field(V:Type*):=Fin 4→V
def fa(A:M4)(v:Field V):Field V:=fun i=>∑j:Fin 4,A i j • v j
def ca(L:Op V)(v:Field V):Field V:=fun i=>L (v i)
lemma fa_mul(A B:M4)(v:Field V):fa (A*B) v=fa A (fa B v):=by
 funext i
 simp only [fa,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
lemma fa_one(v:Field V):fa 1 v=v:=by
 funext i
 simp [fa,Matrix.one_apply,Finset.sum_ite_eq,ite_smul]
lemma fa_scale(s:ℂ)(A:M4)(v:Field V):fa (s•A) v=s•fa A v:=by
 funext i
 simp [fa,Matrix.smul_apply,Finset.smul_sum,smul_smul]
lemma fa_comm_color(A:M4)(L:Op V)(v:Field V):
 fa A (ca L v)=ca L (fa A v):=by
 funext i
 simp [fa,ca,map_sum,map_smul]
lemma fa_add(A:M4)(v w:Field V):fa A (v+w)=fa A v+fa A w:=by
 funext i
 simp [fa,smul_add,Finset.sum_add_distrib]
lemma fa_sub(A:M4)(v w:Field V):fa A (v-w)=fa A v-fa A w:=by
 funext i
 simp [fa,smul_sub,Finset.sum_sub_distrib]
lemma fa_smul_field(A:M4)(s:ℂ)(v:Field V):fa A (s•v)=s•fa A v:=by
 funext i
 simp [fa,Finset.smul_sum,smul_smul,mul_comm]
def toOrig(v:Field V):Field V:=fa U0 v
def fromOrig(v:Field V):Field V:=(1/2:ℂ)•fa U0ᴴ v
theorem from_to(v:Field V):fromOrig (toOrig v)=v:=by
 unfold fromOrig toOrig
 rw [←fa_mul,U0_left,fa_scale,fa_one,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
theorem to_from(v:Field V):toOrig (fromOrig v)=v:=by
 unfold fromOrig toOrig
 rw [fa_smul_field,←fa_mul,U0_right,fa_scale,fa_one,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
def cart(E F Z:Op V):Fin 3→Op V:=![(1/2:ℂ)•(E+F),(-I/2:ℂ)•(E-F),Z]
def spin4(A:Fin 3→M4)(E F Z:Op V)(v:Field V):Field V:=
 ∑i:Fin 3,fa (A i) (ca (cart E F Z i) v)
def mass4(A:Fin 3→M4)(E F Z:Op V)(v:Field V):Field V:=
 ca (orbital E F Z) v-(2:ℂ)•spin4 A E F Z v
theorem spin4_intertwiner(E F Z:Op V)(v:Field V):
 spin4 sourceT E F Z (toOrig v)=toOrig (spin4 P E F Z v):=by
 unfold spin4 toOrig
 have H(i:Fin 3):fa (sourceT i) (ca (cart E F Z i) (fa U0 v))=
   fa U0 (fa (P i) (ca (cart E F Z i) v)):=by
  rw [←fa_comm_color,←fa_mul,actual_intertwiner,fa_mul]
 simp_rw [H]
 rw [Fin.sum_univ_three,Fin.sum_univ_three,fa_add,fa_add]
theorem actual_mass4_intertwiner(E F Z:Op V)(v:Field V):
 mass4 sourceT E F Z (toOrig v)=toOrig (mass4 P E F Z v):=by
 unfold mass4
 rw [spin4_intertwiner]
 unfold toOrig
 rw [fa_sub,fa_smul_field,fa_comm_color]
def top(v:Field V):V×V:=(v 0,v 1)
def bot(v:Field V):V×V:=(v 2,v 3)
def join(v w:V×V):Field V:=![v.1,v.2,w.1,w.2]
theorem join_split(v:Field V):join (top v) (bot v)=v:=by
 funext i;fin_cases i <;>rfl
theorem top_spin(E F Z:Op V)(v:Field V):
 top (spin4 P E F Z v)=spinDot E F Z (top v):=by
 ext <;>simp [top,spin4,P,P1,P2,P3,fa,ca,cart,Fin.sum_univ_three,
   Fin.sum_univ_four,spinDot,LinearMap.smul_apply,LinearMap.add_apply,
   LinearMap.sub_apply,smul_add,smul_sub,smul_smul,Complex.I_mul_I] <;>match_scalars <;>ring_nf <;>norm_num [Complex.I_sq]
theorem bot_spin(E F Z:Op V)(v:Field V):
 bot (spin4 P E F Z v)=spinDot E F Z (bot v):=by
 ext <;>simp [bot,spin4,P,P1,P2,P3,fa,ca,cart,Fin.sum_univ_three,
   Fin.sum_univ_four,spinDot,LinearMap.smul_apply,LinearMap.add_apply,
   LinearMap.sub_apply,smul_add,smul_sub,smul_smul,Complex.I_mul_I] <;>match_scalars <;>ring_nf <;>norm_num [Complex.I_sq]
theorem actual_mass_split(E F Z:Op V)(v:Field V):
 mass4 P E F Z v=join (hardMass E F Z (top v)) (hardMass E F Z (bot v)):=by
 have H:top (mass4 P E F Z v)=hardMass E F Z (top v):=by
  unfold mass4 hardMass
  change (orbital E F Z (v 0)-(2:ℂ)•(spin4 P E F Z v 0),
    orbital E F Z (v 1)-(2:ℂ)•(spin4 P E F Z v 1))=_
  have A:=top_spin E F Z v
  change (spin4 P E F Z v 0,spin4 P E F Z v 1)=_ at A
  change _=(orbital E F Z (v 0)-(2:ℂ)•(spinDot E F Z (v 0,v 1)).1,orbital E F Z (v 1)-(2:ℂ)•(spinDot E F Z (v 0,v 1)).2)
  exact congrArg (fun p:V×V=>(orbital E F Z (v 0)-(2:ℂ)•p.1,orbital E F Z (v 1)-(2:ℂ)•p.2)) A
 have J:bot (mass4 P E F Z v)=hardMass E F Z (bot v):=by
  unfold mass4 hardMass
  change (orbital E F Z (v 2)-(2:ℂ)•(spin4 P E F Z v 2),
    orbital E F Z (v 3)-(2:ℂ)•(spin4 P E F Z v 3))=_
  have A:=bot_spin E F Z v
  change (spin4 P E F Z v 2,spin4 P E F Z v 3)=_ at A
  change _=(orbital E F Z (v 2)-(2:ℂ)•(spinDot E F Z (v 2,v 3)).1,orbital E F Z (v 3)-(2:ℂ)•(spinDot E F Z (v 2,v 3)).2)
  exact congrArg (fun p:V×V=>(orbital E F Z (v 2)-(2:ℂ)•p.1,orbital E F Z (v 3)-(2:ℂ)•p.2)) A
 rw [←H,←J,join_split]
#print axioms from_to
#print axioms to_from
#print axioms actual_mass4_intertwiner
#print axioms actual_mass_split
end AdS5CFT4.SUSY.RankHard
