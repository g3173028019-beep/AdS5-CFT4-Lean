import AdS5CFT4.Moduli.CoulombLandauConnection
import AdS5CFT4.Moduli.CoulombStaticScalarCharge
import AdS5CFT4.Moduli.CoulombGaugeFixedTen
/-! Actual arbitrary finite diagonal smooth magnetic connection in
one spatial plane, with all six commuting scalar eigenvalues. The
root difference is taken before the original gauge-fixed Hessian. -/
noncomputable section
namespace AdS5CFT4.Moduli.MultiPhoton
open Gauge Matrix Finset LandauW CoulombBlock StaticForce
open scoped BigOperators

def oneConn(B:ℝ)(x:RealSix):Label→Smooth:=
  Sum.elim (fun μ=>magConn B 0 (.inl μ)) (fun I=> -(iC*mC (x I)))

def background {N:ℕ}(B:Fin N→ℝ)(x:Positions N):Bosons N Smooth:=
  fun j=>diagonal (fun a=>oneConn (B a) (x a) j)

def bdiff {N:ℕ}(B:Fin N→ℝ)(a b:Fin N):ℝ:=B a-B b

theorem constant_difference(p q:ℝ):mC p-mC q=mC (p-q):=by
  unfold mC const;rw [←map_sub,Complex.ofReal_sub]
theorem half_difference(p q:ℝ):hB p-hB q=hB (p-q):=by
  unfold hB const;rw [←map_sub,←Complex.ofReal_sub];congr 2;ring

theorem oneConn_diff {N:ℕ}(B:Fin N→ℝ)(x:Positions N)(a b:Fin N)(j:Label):
    oneConn (B a) (x a) j-oneConn (B b) (x b) j=
      oneConn (bdiff B a b) (displacement x a b) j:=by
  cases j with
  | inr I=>
    simp only [oneConn,Sum.elim_inr,displacement]
    rw [←constant_difference];ring
  | inl μ=>
    simp only [oneConn,Sum.elim_inl,magConn,Sum.inl.injEq,reduceCtorEq]
    unfold bdiff
    split_ifs <;> try contradiction <;> try norm_num
    all_goals (try rw [←half_difference]);ring

theorem slot_entry {N:ℕ}(i:Label)(Z:Colour N Smooth)(a b:Fin N):
    slotD continuum i Z a b=baseD continuum i (Z a b):=by
  cases i <;>rfl

theorem d_diag {N:ℕ}(i:Label)(f:Fin N→Smooth):
    slotD continuum i (diagonal f)=diagonal (fun a=>baseD continuum i (f a)):=by
  ext a b
  rw [slot_entry]
  by_cases h:a=b
  · subst b;simp
  · simp [Matrix.diagonal_apply_ne _ h]

def rootD(B:ℝ)(d:RealSix)(j:Label)(f:Smooth):Smooth:=
  baseD continuum j f+oneConn B d j*f

theorem actual_root_cov {N:ℕ}(B:Fin N→ℝ)(x:Positions N)(j:Label)
    (Z:Colour N Smooth)(a b:Fin N):
    coupled continuum (background B x) j Z a b=
      rootD (bdiff B a b) (displacement x a b) j (Z a b):=by
  simp only [coupled,background,Gauge.bracket,Matrix.add_apply,Matrix.sub_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,slot_entry,rootD]
  rw [←oneConn_diff B x a b j]
  ring

def rootF(B:ℝ)(d:RealSix)(i j:Label):Smooth:=
  baseD continuum i (oneConn B d j)-baseD continuum j (oneConn B d i)

theorem actual_field {N:ℕ}(B:Fin N→ℝ)(x:Positions N)(i j:Label):
    tensor continuum (background B x) i j=diagonal (fun a=>rootF (B a) (x a) i j):=by
  unfold tensor background rootF Gauge.bracket
  rw [d_diag,d_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  rw [show (fun a=>oneConn (B a) (x a) i*oneConn (B a) (x a) j)=
    (fun a=>oneConn (B a) (x a) j*oneConn (B a) (x a) i) by funext a;ring]
  rw [sub_self,add_zero,←Matrix.diagonal_sub]

theorem rootF_diff {N:ℕ}(B:Fin N→ℝ)(x:Positions N)(a b:Fin N)(i j:Label):
    rootF (B a) (x a) i j-rootF (B b) (x b) i j=
      rootF (bdiff B a b) (displacement x a b) i j:=by
  unfold rootF
  rw [←oneConn_diff B x a b j,←oneConn_diff B x a b i,map_sub,map_sub]
  ring

theorem actual_root_spin {N:ℕ}(B:Fin N→ℝ)(x:Positions N)(Z:Label→Colour N Smooth)
    (j:Label)(a b:Fin N):
    vectorEnd continuum (background B x) Z j a b=
      ∑i:Label,(rootD (bdiff B a b) (displacement x a b) i
        (rootD (bdiff B a b) (displacement x a b) i (Z j a b))-
        2*rootF (bdiff B a b) (displacement x a b) i j*Z i a b):=by
  simp only [vectorEnd,actualBox,Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply,
    actual_root_cov,actual_field,Gauge.bracket,Matrix.diagonal_mul,Matrix.mul_diagonal]
  apply sum_congr rfl;intro i _
  rw [←rootF_diff B x a b i j]
  simp only [two_smul]
  ring

#print axioms actual_root_cov
#print axioms actual_field
#print axioms actual_root_spin
end AdS5CFT4.Moduli.MultiPhoton
