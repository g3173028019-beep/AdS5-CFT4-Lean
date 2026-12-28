import AdS5CFT4.SUSY.FujikawaSpinHeat
import AdS5CFT4.Moduli.CoulombLandauConnection
/-! Actual smooth anti-Hermitian Cartan connection and its
literal finite-colour covariant derivative. Use the existing
true smooth-coordinate construction. The two oriented planes
are independent, with [D0,D1]=iB and [D2,D3]=iC per root.
The previously built magnetic orbital diagonal is even in
the sign of F; reversing that kernel's gauge orientation is
complex conjugation and does not change this diagonal.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.Fujikawa
open AdS5CFT4.Gauge AdS5CFT4.Moduli.LandauW
def gaugePotential(B C:ℝ)(i:Space):Smooth:=
 ![-(const (Complex.I*B/2)*coord 1),const (Complex.I*B/2)*coord 0,
    -(const (Complex.I*C/2)*coord 3),const (Complex.I*C/2)*coord 2] i
def physFlux(B C:ℝ)(i j:Space):ℝ:=
 flux B C i j
lemma d_const_coord(z:ℂ)(i j:Space):
 continuum.partialD i (const z*coord j)=if j=i then const z else 0:=by
 rw [continuum.leibniz,show continuum.partialD i (const z)=0 from d_constant z i,zero_mul,zero_add,coord_deriv]
 by_cases h:j=i <;>simp [h]
lemma half_add(z:ℝ):const (Complex.I*z/2)+const (Complex.I*z/2)=const (Complex.I*z):=by
 unfold const;rw [←map_add];congr 1;ring
lemma actual_potential_deriv(B C:ℝ)(i j:Space):
 continuum.partialD i (gaugePotential B C j)-continuum.partialD j (gaugePotential B C i)=
 const (Complex.I*physFlux B C i j):=by
 fin_cases i <;>fin_cases j <;>
  simp [gaugePotential,physFlux,flux,d_const_coord,map_neg,half_add,const_neg] <;>
  first | (rw [←half_add B] <;>ring) | (rw [←half_add C] <;>ring) | (unfold const;simp <;>ring)

def connection{N:ℕ}(a b:Fin N→ℝ):Connection N Smooth:=
 fun i=>Matrix.diagonal (fun k=>gaugePotential (a k) (b k) i)
theorem matrix_field{N:ℕ}(a b:Fin N→ℝ)(i j:Space):
 curv continuum (connection a b) i j=Matrix.diagonal fun k=>const (Complex.I*physFlux (a k) (b k) i j):=by
 have D(i j:Space):entryD continuum i (connection a b j)=
     Matrix.diagonal (fun k=>continuum.partialD i (gaugePotential (a k) (b k) j)):=by
  apply Matrix.ext;intro k l;by_cases h:k=l <;>simp [entryD_apply,connection,Matrix.diagonal_apply,h]
 rw [curv,D,D]
 have Z:bracket (connection a b i) (connection a b j)=0:=by
  unfold bracket connection
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply sub_eq_zero.mpr
  congr 1
  funext k
  exact mul_comm _ _
 rw [Z,add_zero,Matrix.diagonal_sub]
 congr 1
 funext k
 exact actual_potential_deriv (a k) (b k) i j
lemma half_sub(s t:ℝ):const (Complex.I*s/2)-const (Complex.I*t/2)=const (Complex.I*(s-t:ℝ)/2):=by
 unfold const;rw [←map_sub];congr 1;push_cast;ring
lemma potential_sub(B C b c:ℝ)(i:Space):
 gaugePotential B C i-gaugePotential b c i=gaugePotential (B-b) (C-c) i:=by
 have H:=half_sub B b
 have G:=half_sub C c
 push_cast at H G
 fin_cases i <;>simp [gaugePotential] <;>
 first | (rw [←H];ring) | (rw [←G];ring)

theorem actual_cov_root{N:ℕ}(a b:Fin N→ℝ)(i:Space)(X:Colour N Smooth)(j k:Fin N):
 (cov continuum (connection a b) i X) j k=
 continuum.partialD i (X j k)+gaugePotential (a j-a k) (b j-b k) i*(X j k):=by
 rw [←potential_sub]
 simp [cov,connection,entryD_apply,bracket,Matrix.diagonal_mul,Matrix.mul_diagonal]
 ring
#print axioms actual_potential_deriv
#print axioms matrix_field
#print axioms actual_cov_root
end AdS5CFT4.SUSY.Fujikawa
