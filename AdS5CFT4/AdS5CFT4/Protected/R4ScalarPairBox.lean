import AdS5CFT4.Protected.TauFlatChargedAmplitude
import AdS5CFT4.Localization.VirasoroContact
import AdS5CFT4.Protected.GlobalContactFlatPhase
noncomputable section
namespace AdS5CFT4.Protected.R4ScalarPair
open Real Filter Set Finset MvPolynomial
open AdS5CFT4.Protected.TauFlat
open AdS5CFT4.Localization
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.BulkBubbleAdS5 (massSq)
open AdS5CFT4.Protected.GlobalQuartic (normalizedMode)
open scoped Topology
abbrev P4:=MvPolynomial (Fin 4) ℝ
lemma dot_sum_self {n:ℕ}(g a b:Vec n):dot g (a+b) (a+b)=dot g a a+2*dot g a b+dot g b b:=by
 unfold dot
 rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_congr rfl;intro i _;simp [Pi.add_apply];ring
def pairJet {n:ℕ}(g:Vec n)(p:Fin 2→Vec n)(ix:Fin 2→Fin 4):P4:=
 ∑ i:Fin 2,∑ j:Fin 2,C ((dot g (p i+p j) (p i+p j))^2)*X (ix i)*X (ix j)
lemma actual_pairJet {n:ℕ}(g a b:Vec n)(ha:dot g a a=0)(hb:dot g b b=0)(i j:Fin 4):
 pairJet g ![a,b] ![i,j]=C (2*(-2*dot g a b)^2)*X i*X j:=by
 have A : C ((2*dot g a b)^2) + C ((2*dot g a b)^2)= (C (2*(-2*dot g a b)^2):P4) := by
   rw [←map_add];congr 1;ring
 calc
   _=(C ((2*dot g a b)^2)+C ((2*dot g a b)^2))*X i*X j:=by
     simp [pairJet,Fin.sum_univ_two,dot_sum_self,ha,hb,dot_comm g b a];ring
   _=_:=by rw [A]

def localVertex {n:ℕ}{g:Vec n}(m:Momenta g)(G:ℝ):P4:=C (-G/4)*pairJet g ![m.a,m.b] ![0,1]*pairJet g ![m.c,m.d] ![2,3]
theorem actual_flat_vertex {n:ℕ}{g:Vec n}(m:Momenta g)(G:ℝ):
 pderiv 0 (pderiv 1 (pderiv 2 (pderiv 3 (localVertex m G))))=C (-G*(s m)^4):=by
 unfold localVertex
 rw [actual_pairJet g m.a m.b m.na m.nb,actual_pairJet g m.c m.d m.nc m.nd,(actual_pairings m).1,←s]
 have E:C (-G/4)* (C (2*(s m)^2)*X (0:Fin 4)*X 1)*(C (2*(s m)^2)*X 2*X 3)=C (-G*(s m)^4)*X (0:Fin 4)*X 1*X 2*X 3:=by
   calc
     _=(C (-G/4)*C (2*(s m)^2)*C (2*(s m)^2))*X (0:Fin 4)*X 1*X 2*X 3:=by ring
     _=_:=by rw [←map_mul,←map_mul];congr 5;ring
 rw [E]
 simp [pderiv_mul,pderiv_C,pderiv_X,Pi.single_apply]
def stringRead(κ s t u l:ℝ):ℝ:=κ^2*s^4/64*((AdS5CFT4.Localization.VirasoroContact.F s t u l-1)/(l^3*(s*t*u)))
theorem actual_string_read(κ s t u:ℝ)(H:s+t+u=0)(N:s*t*u≠0):
 Tendsto (stringRead κ s t u) (𝓝[≠] 0) (𝓝 (κ^2*AdS5CFT4.Localization.IIBR4Constant.zeta 3*s^4/32)):=by
 have T:=(AdS5CFT4.Localization.VirasoroContact.tree_contact H N).const_mul (κ^2*s^4/64)
 convert T using 1 <;>(try rfl)<;>ring
def box(L d:ℝ)(u:ℝ→ℝ)(x:ℝ):ℝ:=separatedKG L 0 d 0 u x
lemma box_ground(L d:ℝ)(HL:0<L)(x:ℝ)(X:0<x)(Y:x<1):box L d (mode d 0 0) x=massSq L d*mode d 0 0 x:=by
 have H:=physical_normal_modes (L:=L) HL X Y d 0 0
 unfold box separatedKG massSq at *
 simp only [omega,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero] at H ⊢
 linear_combination H
lemma box_scale(L d a:ℝ)(u:ℝ→ℝ)(x:ℝ):box L d (fun t=>a*u t) x=a*box L d u x:=by
 unfold box separatedKG
 simp_rw [deriv_const_mul_field]
 rw [show (fun t=>radialCurrentCoeff L t*(a*deriv u t))=fun t=>a*(radialCurrentCoeff L t*deriv u t) by funext t;ring,deriv_const_mul_field]
 ring
lemma box_congr(L d:ℝ)(u v:ℝ→ℝ)(H:∀x:ℝ,0<x→x<1→u x=v x)(x:ℝ)(X:0<x)(Y:x<1):box L d u x=box L d v x:=by
 have D(y:ℝ)(A:0<y)(B:y<1):deriv u y=deriv v y:=by
   apply Filter.EventuallyEq.deriv_eq
   filter_upwards [isOpen_Ioo.mem_nhds (show y∈Ioo (0:ℝ) 1 from ⟨A,B⟩)] with t ht
   exact H t ht.1 ht.2
 have E:(fun t=>radialCurrentCoeff L t*deriv u t)=ᶠ[𝓝 x](fun t=>radialCurrentCoeff L t*deriv v t):=by
   filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨X,Y⟩)] with t ht
   rw [D t ht.1 ht.2]
 unfold box separatedKG;rw [E.deriv_eq,H x X Y]
lemma normalized_box(L d:ℝ)(HL:0<L)(x:ℝ)(X:0<x)(Y:x<1):box L d (normalizedMode L d) x=massSq L d*normalizedMode L d x:=by
 unfold normalizedMode;rw [box_scale,box_ground L d HL x X Y];ring
theorem actual_box_square(L d:ℝ)(HL:0<L)(x:ℝ)(X:0<x)(Y:x<1):box L d (box L d (normalizedMode L d)) x=(massSq L d)^2*normalizedMode L d x:=by
 rw [box_congr L d (box L d (normalizedMode L d)) (fun y=>massSq L d*normalizedMode L d y) (fun y A B=>normalized_box L d HL y A B) x X Y,box_scale,normalized_box L d HL x X Y];ring
#print axioms actual_flat_vertex
#print axioms actual_string_read
#print axioms actual_box_square
end AdS5CFT4.Protected.R4ScalarPair
