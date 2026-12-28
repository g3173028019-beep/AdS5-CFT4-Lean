import AdS5CFT4.Perturbative.DyonicMagnonEnds
import AdS5CFT4.Perturbative.MagnonNumberShell

/-! # An independently realized integer-charge algebra/string comparison

For charge n>0, give the fundamental oscillator coefficient g/n, not g:
applying central generators to homogeneous degree n restores the same
physical momentum character g(1−e^{ip}). The energy operator obtained by
summing the two diagonal mixed supercharge brackets is then
√(n²+16g² sin²(p/2)). Independently, assign J₂=n to the genuine
two-spin string at tension T=2g and compute E−J₁. Equality of the
formulas is not a statement that the quantum S-matrix has a pole or that
classical string quantization is exact in finite volume. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial Real Complex Filter
open scoped Topology ComplexConjugate
set_option linter.unusedSimpArgs false

def Hamt (a b c d : ℂ) (f : Wave) (x y : Bool) :=
  qop a b false false (sop c d false false f) x y+sop c d false false (qop a b false false f) x y+
  (qop a b true true (sop c d true true f) x y+sop c d true true (qop a b true true f) x y)
theorem Hamt_number (a b c d : ℂ) (f : Wave) (x y : Bool) : Hamt a b c d f x y=C (a*d+b*c)*num f x y:=by
  apply mul_left_cancel₀ (two_ne_zero : (2:Poly)≠0)
  rw [Hamt,mul_add,QSoperator,QSoperator];simp [even2,kr];ring

def massive (n : ℕ) (g p : ℝ) :=Real.sqrt ((n:ℝ)^2+16*g^2*Real.sin (p/2)^2)
theorem mass_n {n : ℕ} (N : 0<n) (g p : ℝ) : (n:ℝ)*energy (g/n) p=massive n g p:=by
  have P : 0<(n:ℝ):=by exact_mod_cast N
  symm;apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg P.le (energy_pos _ _).le)).2
  rw [mul_pow,energy_sq,charge_norm];field_simp [P.ne'];ring

theorem genuine_short_shell {n : ℕ} (N : 0<n) (g p : ℝ) {f : Wave} (F : Shell n f) (x y : Bool) :
    let a : ℂ:=aa (g/n) p;let b:=bb (g/n) p;let c:=conj b;let d:=conj a;
    (∀i j,Shell n (qop a b i j f) ∧ Shell n (sop c d i j f)) ∧
    qop a b false false (qop a b true true f) x y+qop a b true true (qop a b false false f) x y=C (charge g p)*f x y ∧
    sop c d false false (sop c d true true f) x y+sop c d true true (sop c d false false f) x y=C (conj (charge g p))*f x y ∧
    Hamt a b c d f x y=C ((massive n g p:ℝ):ℂ)*f x y:=by
  dsimp only
  obtain ⟨_,P,K,E⟩:=realization (g/n) p
  have NN : (n:ℂ)≠0:=by exact_mod_cast N.ne'
  have T : charge (g/n) p*(n:ℂ)=charge g p:=by unfold charge;push_cast;field_simp
  have U : conj (charge (g/n) p)*(n:ℂ)=conj (charge g p):=by rw [←T,map_mul];simp
  have V : (energy (g/n) p:ℂ)*(n:ℂ)=(massive n g p:ℂ):=by
    rw [mul_comm];exact_mod_cast mass_n N g p
  have FS : num f x y=C (n:ℂ)*f x y:=congrFun (congrFun F x) y
  refine ⟨fun i j=>⟨shell_op F _ _ _ _ _ _,shell_op F _ _ _ _ _ _⟩,?_,?_,?_⟩
  · rw [QQoperator,P,FS];simp only [eps,sg,Bool.false_eq_true,Bool.false_eq_true,ite_false,mul_one]
    rw [←mul_assoc,←map_mul,T]
  · rw [SSoperator,K,FS];simp only [eps,sg,Bool.false_eq_true,Bool.false_eq_true,ite_false,mul_one]
    rw [←mul_assoc,←map_mul,U]
  · rw [Hamt_number,E,FS,←mul_assoc,←map_mul,V]

theorem short_string_match {n : ℕ} (N : 0<n) {p g : ℝ} (P : 0<p) (Q : p<2*Real.pi) (G : 0<g) (t : ℝ) :
    let k:=GiantMagnon.Dyonic.actual P Q (n/(2*(2*g)*Real.sin (p/2)^2))
    (∃f : Wave,Shell n f ∧ f false false≠0) ∧
    Tendsto (fun R=>GiantMagnon.Dyonic.J 2 3 k (2*g) t (-R) R) atTop (𝓝 (n:ℝ)) ∧
    Tendsto (fun R=>GiantMagnon.energy (2*g) t (-R) R-GiantMagnon.Dyonic.J 0 1 k (2*g) t (-R) R)
      atTop (𝓝 ((n:ℝ)*energy (g/n) p)):=by
  obtain ⟨H,V⟩:=GiantMagnon.Dyonic.fixed_internal_spin P Q (T:=2*g) (by positivity) (n:ℝ) t
  refine ⟨⟨scalar_seed n,inhabited n⟩,H,?_⟩
  rw [mass_n N,massive,show (n:ℝ)^2+16*g^2*Real.sin (p/2)^2=(n:ℝ)^2+(2*(2*g)*Real.sin (p/2))^2 by ring]
  exact V
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.genuine_short_shell
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.short_string_match
