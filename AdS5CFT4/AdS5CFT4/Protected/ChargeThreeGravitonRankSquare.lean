import AdS5CFT4.Protected.GravitonEinstein

/-! The second rank-one radial power needed for the genuine charge-three
Einstein solution. All five Palatini curvature directions are evaluated
before the trace, not substituted from a solved massless propagator. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Three
open Real Filter VectorExchange
open scoped Topology

def f(a b p:P):ℝ:=S a b p^2
def rank(a b:P):T2:=fun p i j=>f a b p*D a b p i*D a b p j
lemma regF {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(c:ℝ)(i:I):
 regular (fun p=>c*f a b p) p i:=((regS hz ha hb i).pow 2).const_mul c
lemma df {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(c:ℝ)(i:I):
 fgrad (fun p=>c*f a b p) p i=2*(c*f a b p)*N a b p i:=by
 have H:=(((kD hz ha i).fun_mul (kD hz hb i)).fun_pow 2).const_mul c
 unfold fgrad dir f S;rw [H.deriv];simp only [seg0]
 unfold N;norm_num;field_simp [hz.ne'] <;>ring
lemma first_rank {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (rank a b) p k i j=f a b p*(3*N a b p k*D a b p i*D a b p j+
 D a b p k*(N a b p i*D a b p j+D a b p i*N a b p j)/2):=by
 have H:=((((regF hz ha hb 1 k).hasDerivAt.fun_mul (regD hz ha hb k i).hasDerivAt).fun_mul (regD hz ha hb k j).hasDerivAt)).deriv
 simp only [one_mul,Pi.mul_apply,seg0] at H
 have A:=df hz ha hb 1 k;have B:=dD hz ha hb k i;have C':=dD hz ha hb k j
 simp only [one_mul] at A
 unfold d2 fgrad dcov dir at *;unfold rank;rw [H]
 linear_combination (D a b p i*D a b p j)*A+(f a b p*D a b p j)*B+(f a b p*D a b p i)*C'

def gammaRank(a b:P):T3:=sum3
 (tri (fun p=>(3/2:ℝ)*f a b p) (D a b) (N a b) (D a b))
 (tri (fun p=>(3/2:ℝ)*f a b p) (D a b) (D a b) (N a b))
 (tri (fun p=>2*f a b p) (N a b) (D a b) (D a b))
lemma palatini_rank {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 connection (rank a b) p i j k=gammaRank a b p i j k:=by
 unfold connection gammaRank sum3 tri;simp_rw [first_rank hz ha hb];ring
lemma true_rank_curv {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(q i j k:I):
 d3 (connection (rank a b)) p q i j k=d3 (gammaRank a b) p q i j k:=by
 have H:∀ᶠ t in 𝓝 (0:ℝ),0<seg p q t 0:=(pD p q 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
 have E:(fun t=>connection (rank a b) (seg p q t) i j k)=ᶠ[𝓝 0]fun t=>gammaRank a b (seg p q t) i j k:=H.mono (fun _ h=>palatini_rank h ha hb i j k)
 unfold d3 dir;rw [E.deriv_eq];simp_rw [palatini_rank hz ha hb]

def ricRank (n d:P)(i j k:I):ℝ:=
 -(15/4:ℝ)*(d i*d j)*(n k*n k)+(15/4:ℝ)*(d i*n j+d j*n i)*(n k*d k)+
 (3*del i j-15/4*(n i*n j))*(d k*d k)-3*d j*(del k i*d k)-2*d i*(del k j*d k)+2*d i*d j
lemma curv_rank_component {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 d3 (connection (rank a b)) p k k i j-d3 (connection (rank a b)) p j k i k=f a b p*ricRank (N a b p) (D a b p) i j k:=by
 have X (q i j k:I):=triReg _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
 have Y (q i j k:I):=triReg _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
 have Z (q i j k:I):=triReg _ _ _ _ p q i j k (regF hz ha hb 2 q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 have XE (q i j k:I):=triD _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
 have YE (q i j k:I):=triD _ _ _ _ p q i j k (regF hz ha hb (3/2) q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
 have ZE (q i j k:I):=triD _ _ _ _ p q i j k (regF hz ha hb 2 q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 have GE (q i j k:I):=sum3D _ _ _ p q i j k (X q i j k) (Y q i j k) (Z q i j k)
 simp_rw [true_rank_curv hz ha hb];unfold gammaRank;rw [GE,GE]
 simp_rw [XE,YE,ZE,df hz ha hb,dN hz ha hb,dD hz ha hb,del_self]
 unfold ricRank;rw [del_symm j k,del_symm j i];ring

theorem actual_rank_square {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 einstein (rank a b) p i j=f a b p*((15/2*C a b p-6)*D a b p i*D a b p j-
 15/2*C a b p*N a b p i*N a b p j+6*C a b p*del i j):=by
 have A:=NN hz ha hb;have B:=ND hz ha hb;have E:=DD hz ha hb;unfold inner5 at A B E
 unfold einstein;simp_rw [curv_rank_component hz ha hb,←Finset.mul_sum]
 simp only [ricRank,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 rw [A,B,E,delta_contract,delta_contract];simp [rank];ring

#print axioms actual_rank_square
end AdS5CFT4.Protected.Witten.Graviton.Three
