import AdS5CFT4.Protected.CubicColorDoubleWick
import AdS5CFT4.Protected.CubicColorPolarization
import AdS5CFT4.Protected.Traceless334Coefficient

/-! Exact finite-SU(N) four identical degree-three half-BPS free insertions.
All connected color graph coefficients are the actual matrix Gaussian
integrals of the symmetric cubic trace vertices. The only spacetime input
is the ordinary separated scalar pair covariance/null polarizations.
No interacting-coupling protection of the entire four-point is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset
open AdS5CFT4.Protected.OneBridge (tTrace su_norm3)

/-- The genuine centered trace two-point norm, independently computed from
all original matrix contractions. -/
def norm3(N:ℕ):ℂ:=Gaussian.inner (tTrace N 3) (tTrace N 3)
def rawDouble(N:ℕ):ℂ:=3^4*repeatedMeasure N
def rawTetra(N:ℕ):ℂ:=6^4*measured (tetraWeight (N:=N))

lemma norm3_color(N:ℕ)(hN:0<N):norm3 N=6*colorNorm N:=by
 rw [norm3,su_norm3 hN,actual_color_norm hN.ne',factor2]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp;ring

lemma rank_factors{N:ℕ}(hN:3≤N):(N:ℂ)≠0∧(N:ℂ)^2-1≠0∧(N:ℂ)^2-4≠0:=by
 have H:(3:ℝ)≤N:=by exact_mod_cast hN
 have A:(0:ℝ)<N:=by linarith
 have B:0<(N:ℝ)^2-1:=by nlinarith
 have C:0<(N:ℝ)^2-4:=by nlinarith
 exact ⟨by exact_mod_cast A.ne',by exact_mod_cast B.ne',by exact_mod_cast C.ne'⟩

theorem raw_double_exact{N:ℕ}(hN:0<N):rawDouble N=324*(factor2 N)^2*((N:ℂ)^2-1):=by
 rw [rawDouble,actual_repeated_measure,actual_double_network hN.ne']
 ring

theorem raw_tetra_exact{N:ℕ}(hN:0<N):rawTetra N=1296*factor3 N*factor2 N*((N:ℂ)^2-1):=by
 rw [rawTetra,actual_tetra_measure,actual_tetra_network hN.ne',actual_color_norm hN.ne']
 ring

/-- Exact connected graph weights measured relative to the actual two-point normalization. -/
theorem normalized_double{N:ℕ}(hN:3≤N):rawDouble N/(norm3 N)^2=9/((N:ℂ)^2-1):=by
 have P:0<N:=by omega
 rw [raw_double_exact P,norm3,su_norm3 P,factor2]
 obtain ⟨A,B,C⟩:=rank_factors hN
 field_simp [A,B,C];ring

theorem normalized_tetra{N:ℕ}(hN:3≤N):rawTetra N/(norm3 N)^2=18*((N:ℂ)^2-12)/(((N:ℂ)^2-1)*((N:ℂ)^2-4)):=by
 have P:0<N:=by omega
 rw [raw_tetra_exact P,norm3,su_norm3 P,factor2,factor3]
 obtain ⟨A,B,C⟩:=rank_factors hN
 field_simp [A,B,C];ring

/-- Degree-three at each of four distinct positions forces opposite edges to
carry the same multiplicity: this is the actual nonnegative graph constraint. -/
theorem opposite_edges(a b c d e f:ℕ)(h1:a+b+c=3)(h2:a+d+e=3)(h3:b+d+f=3)(h4:c+e+f=3):
 a=f∧b=e∧c=d:=by omega

theorem channel_classes(a b c:ℕ)(h:a+b+c=3):
 (a=3∨b=3∨c=3)∨(a=1∧b=1∧c=1)∨(a=2∨b=2∨c=2):=by omega

/-- Four-vertex three-row channel coefficient in the identified graph
classes. Relabeling insertion positions simply permutes these monomials. -/
def channelColor(N a b c:ℕ):ℂ:=if a=3∨b=3∨c=3 then (norm3 N)^2 else
 if a=1∧b=1∧c=1 then rawTetra N else rawDouble N

/-- The complete separated scalar covariance graph polynomial. x and y are
ratios of products of opposite scalar/null-polarization propagators, not
spacetime cross ratios with R factors stripped. -/
def channelPolynomial(N:ℕ)(x y:ℂ):ℂ:=∑a∈range 4,∑b∈range 4,
 if a+b≤3 then channelColor N a b (3-a-b)*x^b*y^(3-a-b)/(norm3 N)^2 else 0

theorem norm3_ne_zero{N:ℕ}(hN:3≤N):norm3 N≠0:=by
 have P:0<N:=by omega
 rw [norm3,su_norm3 P]
 obtain ⟨A,B,C⟩:=rank_factors hN
 exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) B) C) A

theorem actual_3333_free{N:ℕ}(hN:3≤N)(x y:ℂ):
 channelPolynomial N x y=1+x^3+y^3+9/((N:ℂ)^2-1)*(x+x^2+y+y^2+x^2*y+x*y^2)+
 18*((N:ℂ)^2-12)/(((N:ℂ)^2-1)*((N:ℂ)^2-4))*x*y:=by
 let bD:ℂ:=9/((N:ℂ)^2-1)
 let bT:ℂ:=18*((N:ℂ)^2-12)/(((N:ℂ)^2-1)*((N:ℂ)^2-4))
 have H(a b c:ℕ):channelColor N a b c/(norm3 N)^2=
   if a=3∨b=3∨c=3 then 1 else if a=1∧b=1∧c=1 then bT else bD:=by
  unfold channelColor
  split_ifs <;> simp [norm3_ne_zero hN,bT,bD,normalized_double hN,normalized_tetra hN]
 have E(a b c:ℕ):channelColor N a b c*x^b*y^c/(norm3 N)^2=
   (if a=3∨b=3∨c=3 then 1 else if a=1∧b=1∧c=1 then bT else bD)*x^b*y^c:=by
  rw [show channelColor N a b c*x^b*y^c/(norm3 N)^2=(channelColor N a b c/(norm3 N)^2)*x^b*y^c by ring,H]
 unfold channelPolynomial
 simp_rw [E]
 simp only [sum_range_succ]
 norm_num
 change _=1+x^3+y^3+bD*(x+x^2+y+y^2+x^2*y+x*y^2)+bT*x*y
 ring

#print axioms norm3_color
#print axioms normalized_double
#print axioms normalized_tetra
#print axioms actual_3333_free
end AdS5CFT4.Protected.CubicColor
