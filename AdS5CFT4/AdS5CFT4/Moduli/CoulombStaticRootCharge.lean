import AdS5CFT4.Moduli.RootSpectrum
/-! Actual finite-color canonical Cartan normalization and root couplings
for separated massive W particles. We use the original compact matrix
connection i g diag A; the ordered trace coefficient is 1/(4g²).
The neutral overall U(1) does not couple to a root. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Matrix Finset
open scoped BigOperators

def root {N:ℕ}(a b:Fin N)(i:Fin N):ℝ:=
  (if i=a then 1 else 0)-(if i=b then 1 else 0)

def dot {ι:Type*}[Fintype ι](v w:ι→ℝ):ℝ:=∑ i,v i*w i

theorem root_pair {N:ℕ}(a b:Fin N)(v:Fin N→ℝ):
    dot (root a b) v=v a-v b:=by
  unfold dot root
  simp only [sub_mul,sum_sub_distrib]
  simp [ite_mul]

theorem root_traceless {N:ℕ}(a b:Fin N):∑ i,root a b i=0:=by
  simpa [dot] using root_pair a b (fun _=>1)

theorem root_squared {N:ℕ}{a b:Fin N}(h:a≠b):
    dot (root a b) (root a b)=2:=by
  rw [root_pair];norm_num [root,h,Ne.symm h]

theorem root_reverse {N:ℕ}(a b:Fin N):
    root b a=fun i=> -root a b i:=by ext i;unfold root;ring

theorem root_orthogonal {N:ℕ}{a b c d:Fin N}
    (ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d):
    dot (root a b) (root c d)=0:=by
  rw [root_pair];simp [root,ac,ad,bc,bd]

def compactDiag {N:ℕ}(g:ℝ)(v:Fin N→ℝ):Color N:=
  Matrix.diagonal (fun i=>Complex.I*((g*v i:ℝ):ℂ))

def photonCharge {N:ℕ}(g:ℝ)(a b:Fin N)(i:Fin N):ℝ:=g*root a b i

theorem photon_charge_pair {N:ℕ}(g:ℝ)(a b:Fin N)(v:Fin N→ℝ):
    dot (photonCharge g a b) v=g*(v a-v b):=by
  unfold photonCharge dot
  simp only [mul_assoc,←mul_sum,show (∑ i,root a b i*v i)=dot (root a b) v by rfl,root_pair]

theorem original_bracket_charge {N:ℕ}(g:ℝ)(v:Fin N→ℝ)(Z:Color N)(a b:Fin N):
    bracket (compactDiag g v) Z a b=
      Complex.I*(dot (photonCharge g a b) v:ℂ)*Z a b:=by
  simp only [bracket,compactDiag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    photon_charge_pair,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem cartan_trace {N:ℕ}(g:ℝ)(v w:Fin N→ℝ):
    Matrix.trace (compactDiag g v*compactDiag g w)=
      ((-(g^2)*dot v w:ℝ):ℂ):=by
  unfold Matrix.trace dot compactDiag
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Complex.ofReal_mul]
  calc
    _=Complex.I^2*(g:ℂ)^2*((v i:ℂ)*(w i:ℂ)):=by ring
    _=_:=by rw [Complex.I_sq];ring

def normalK(g:ℝ):ℝ:=1/(4*g^2)

theorem canonical_trace {N:ℕ}{g:ℝ}(gp:0<g)(v w:Fin N→ℝ):
    (normalK g:ℂ)*Matrix.trace (compactDiag g v*compactDiag g w)=
        ((-(1/4)*dot v w:ℝ):ℂ) ∧
    2*(normalK g:ℂ)*Matrix.trace (compactDiag g v*compactDiag g w)=
        ((-(1/2)*dot v w:ℝ):ℂ):=by
  rw [cartan_trace]
  constructor <;> push_cast <;> unfold normalK <;> push_cast <;>
    field_simp [show (g:ℂ)≠0 by exact_mod_cast gp.ne'] <;>ring

theorem photon_dot {N:ℕ}(g:ℝ)(a b c d:Fin N):
    dot (photonCharge g a b) (photonCharge g c d)=
      g^2*dot (root a b) (root c d):=by
  unfold photonCharge dot
  rw [mul_sum]
  apply sum_congr rfl;intro i _;ring

theorem physical_SU2_charge {N:ℕ}{a b:Fin N}(h:a≠b)(g:ℝ):
    dot (photonCharge g a b) (photonCharge g a b)=(Real.sqrt 2*g)^2:=by
  rw [photon_dot,root_squared h,mul_pow,Real.sq_sqrt (by norm_num)];ring

#print axioms original_bracket_charge
#print axioms canonical_trace
#print axioms physical_SU2_charge
end AdS5CFT4.Moduli.StaticForce
