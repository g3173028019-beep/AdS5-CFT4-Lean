import AdS5CFT4.Protected.TauFlatGravitonSew
import AdS5CFT4.Protected.TauDiskVertex

/-! Charged axion-dilaton tree amplitude in flat Einstein frame.
Canonical 1/(2κ²) overall action, disk w=κ φ with complex scalar
kinetic −∂φ∂barφ. The actual four-slot disk variation is retained.
Physical de Donder propagator −iP/q² and scalar stress vertex
−iκ V (all incoming Fourier convention) are the independent
canonical source/LSZ inputs. Comparison: arXiv:2406.12959 Eq.14–16,32,
IIB two chiral/two antichiral component s⁴ M, M_sugra=κ²/(stu).
This is not a derivation of the whole AdS4pt correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.TauFlat
open Finset Complex
open AdS5CFT4.Protected.Tau.Disk

structure Momenta {n:ℕ}(g:Vec n) where
 a : Vec n
 b : Vec n
 c : Vec n
 d : Vec n
 na:dot g a a=0
 nb:dot g b b=0
 nc:dot g c c=0
 nd:dot g d d=0
 conserved:a+b+c+d=0
lemma row_sum {n:ℕ}{g:Vec n}(m:Momenta g)(x:Vec n):
 dot g x m.a+dot g x m.b+dot g x m.c+dot g x m.d=0:=by
 have H:=congrArg (dot g x) m.conserved
 simpa only [dot_add_right,dot_zero_right] using H
lemma actual_pairings {n:ℕ}{g:Vec n}(m:Momenta g):
 dot g m.c m.d=dot g m.a m.b ∧ dot g m.b m.d=dot g m.a m.c ∧
 dot g m.b m.c=dot g m.a m.d ∧ dot g m.a m.b+dot g m.a m.c+dot g m.a m.d=0:=by
 have A:=row_sum m m.a
 have B:=row_sum m m.b
 have C:=row_sum m m.c
 have D:=row_sum m m.d
 rw [m.na] at A
 rw [m.nb,dot_comm g m.b m.a] at B
 rw [m.nc,dot_comm g m.c m.a,dot_comm g m.c m.b] at C
 rw [m.nd,dot_comm g m.d m.a,dot_comm g m.d m.b,dot_comm g m.d m.c] at D
 exact ⟨by linarith only [A,B,C,D],by linarith only [A,B,C,D],by linarith only [A,B,C,D],by linarith only [A]⟩
def s {n:ℕ}{g:Vec n}(m:Momenta g):ℝ:= -2*dot g m.a m.b
def t {n:ℕ}{g:Vec n}(m:Momenta g):ℝ:= -2*dot g m.a m.c
def u {n:ℕ}{g:Vec n}(m:Momenta g):ℝ:= -2*dot g m.a m.d
lemma actual_mandelstam {n:ℕ}{g:Vec n}(m:Momenta g):s m+t m+u m=0:=by
 unfold s t u;linarith only [(actual_pairings m).2.2.2]
lemma true_t_sew {n:ℕ}{g:Vec n}(m:Momenta g)(hg:∀i,g i^2=1)(hn:2<n):
 sewing g (stress g m.a m.c) (stress g m.b m.d)= -s m*u m:=by
 rw [actual_stress_sewing _ _ _ _ _ hg hn]
 rcases actual_pairings m with ⟨H1,H2,H3,H4⟩
 rw [H1,H2,dot_comm g m.c m.b,H3]
 unfold s u
 rw [show dot g m.a m.c= -(dot g m.a m.b+dot g m.a m.d) by linarith only [H4]]
 ring
lemma true_u_sew {n:ℕ}{g:Vec n}(m:Momenta g)(hg:∀i,g i^2=1)(hn:2<n):
 sewing g (stress g m.a m.d) (stress g m.b m.c)= -s m*t m:=by
 rw [actual_stress_sewing _ _ _ _ _ hg hn]
 rcases actual_pairings m with ⟨H1,H2,H3,H4⟩
 rw [dot_comm g m.d m.c,H1,dot_comm g m.d m.b,H2,H3]
 unfold s t
 rw [show dot g m.a m.d= -(dot g m.a m.b+dot g m.a m.c) by linarith only [H4]]
 ring

def cx {n:ℕ}(a:Vec n):Fin n→ℂ:=fun i=>(a i:ℂ)
lemma kinetic_real {n:ℕ}(g a b:Vec n):kineticC (eta g) (cx a) (cx b)=(dot g a b:ℂ):=by
 unfold kineticC eta cx dot
 push_cast
 apply sum_congr rfl;intro i _
 simp [apply_ite,ite_mul,mul_ite]

def jet {n:ℕ}(κ:ℝ)(a:Vec n):Fin n→ℂ:=((κ:ℂ)*Complex.I) • cx a
lemma actual_plane_jet {n:ℕ}(κ:ℝ)(g a b:Vec n):kineticC (eta g) (jet κ a) (jet κ b)= -(κ^2*dot g a b:ℝ):=by
 unfold jet;rw [kineticC_scale_left,kineticC_scale_right,kinetic_real]
 push_cast
 calc
   _=(κ:ℂ)^2*(Complex.I*Complex.I)*(dot g a b:ℂ):=by ring
   _=_:=by rw [Complex.I_mul_I];ring
/-- Actual common original action factor and the four-polarized
coefficient of the quartic disk term with w=κ φ and ∂w=iκpφ. -/
def contact {n:ℕ}{g:Vec n}(κ:ℝ)(m:Momenta g):ℂ:=
 ((1/(2*κ^2):ℝ):ℂ)*diff4 (chargedPath (eta g) (κ:ℂ) (κ:ℂ) (κ:ℂ) (κ:ℂ) (jet κ m.a) (jet κ m.b) (jet κ m.c) (jet κ m.d))
theorem actual_contact {n:ℕ}{g:Vec n}(κ:ℝ)(hk:κ≠0)(m:Momenta g):contact κ m=(2*κ^2*s m:ℝ):=by
 unfold contact
 rw [physical_four_vertex]
 simp_rw [actual_plane_jet]
 push_cast
 rcases actual_pairings m with ⟨H1,H2,H3,H4⟩
 have E:dot g m.b m.d+dot g m.b m.c+dot g m.a m.d+dot g m.a m.c=s m:=by unfold s;linarith only [H2,H3,H4]
 have R:((dot g m.b m.d:ℂ)+(dot g m.b m.c:ℂ)+(dot g m.a m.d:ℂ)+(dot g m.a m.c:ℂ))=(s m:ℂ):=by exact_mod_cast E
 have K:(κ:ℂ)≠0:=by exact_mod_cast hk
 calc
  _=(2:ℂ)*(κ:ℂ)^2*((dot g m.b m.d:ℂ)+(dot g m.b m.c:ℂ)+(dot g m.a m.d:ℂ)+(dot g m.a m.c:ℂ)):=by field_simp [K]<;>ring
  _=_:=by rw [R] <;> ring

/-- The real canonical prop denominator is q²=−t or −u.
Products of two −iκ V and the propagator −iP/q² give iκ²Sew/q².
The overall i is stripped from this amplitude. -/
def amplitude {n:ℕ}{g:Vec n}(κ:ℝ)(m:Momenta g):ℂ:=contact κ m+
 ((-(κ^2)*sewing g (stress g m.a m.c) (stress g m.b m.d)/t m
   -(κ^2)*sewing g (stress g m.a m.d) (stress g m.b m.c)/u m:ℝ):ℂ)
theorem actual_tree {n:ℕ}{g:Vec n}(κ:ℝ)(hk:κ≠0)(m:Momenta g)(hg:∀i,g i^2=1)(hn:2<n)(ht:t m≠0)(hu:u m≠0):
 amplitude κ m=(κ^2*s m^3/(t m*u m):ℝ):=by
 unfold amplitude
 rw [actual_contact κ hk,true_t_sew m hg hn,true_u_sew m hg hn,←Complex.ofReal_add]
 congr 1
 have H:s m= -(t m+u m):=by linarith only [actual_mandelstam m]
 rw [H]
 field_simp [ht,hu] <;>ring

def reduced (κ s' t' u':ℝ):ℝ:=κ^2/(s'*t'*u')
theorem actual_IIB_component {n:ℕ}{g:Vec n}(κ:ℝ)(hk:κ≠0)(m:Momenta g)(hg:∀i,g i^2=1)(hn:2<n)(hs:s m≠0)(ht:t m≠0)(hu:u m≠0):
 amplitude κ m=(s m^4*reduced κ (s m) (t m) (u m):ℝ):=by
 rw [actual_tree κ hk m hg hn ht hu]
 congr 1
 unfold reduced;field_simp [hs,ht,hu] <;>ring
#print axioms actual_pairings
#print axioms actual_contact
#print axioms actual_tree
#print axioms actual_IIB_component
end AdS5CFT4.Protected.TauFlat
