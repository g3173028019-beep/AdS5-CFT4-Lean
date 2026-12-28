import AdS5CFT4.Moduli.CoulombVectorFourier
import AdS5CFT4.Moduli.CoulombJointMassVertex
/-! Actual bosonic complexified root Fourier fields in the
original four-dimensional continuum chart, with six scalar
labels. The ten covector entries are bookkeeping for
`∂_μ, −i[X_I,·]`, not ten independent spacetime derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Matrix ScalarPhoton LandauW Complex Finset
open scoped BigOperators

abbrev Cov10:=Label→ℝ
def weight10:Label→ℝ:=Sum.elim eta (fun _=>1)
def dot10(u v:Cov10):ℝ:=∑i,weight10 i*u i*v i
def fullMomentum {N:ℕ}(x:Positions N)(a b:Fin N)(p:V4):Cov10:=
    Sum.elim (lower p) (fun I=> -displacement x a b I)

def rootVacuum {N:ℕ}(x:Positions N):Bosons N Smooth:=
    pack (fun _=>0) (fun I=>diagonal (fun a=>const (-Complex.I*(x a I:ℂ))))
def rootWave {N:ℕ}(a b:Fin N)(p:V4)(u:Cov10):Bosons N Smooth:=
    fun i=>Matrix.single a b (const (u i:ℂ)*scalarMode p)
def rootUnit {N:ℕ}(a b:Fin N):Color N:=Matrix.single a b 1

theorem actual_wave_value {N:ℕ}(a b:Fin N)(p:V4)(u:Cov10)(i:Label):
    evColour 0 (rootWave a b p u i)=(u i:ℂ) • rootUnit a b:=by
  ext c d
  change ev 0 (rootWave a b p u i c d)=_
  simp only [rootWave,rootUnit,Matrix.single_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;>simp [actual_mode_origin]

theorem actual_coupled_root {N:ℕ}(x:Positions N)(a b:Fin N)(p:V4)(u:Cov10)(i j:Label):
    evColour 0 (coupled continuum (rootVacuum x) i (rootWave a b p u j))=
      (Complex.I*(fullMomentum x a b p i:ℂ)*(u j:ℂ)) • rootUnit a b:=by
  cases i with
  | inl μ =>
    have H:coupled continuum (rootVacuum x) (.inl μ) (rootWave a b p u j)=
      entryD continuum μ (rootWave a b p u j):=by
      simp [coupled,slotD,rootVacuum,pack,Gauge.bracket]
    rw [H]
    ext c d
    change ev 0 (continuum.partialD μ (rootWave a b p u j c d))=_
    simp only [rootWave,rootUnit,Matrix.single_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs
    · rw [continuum.leibniz,show continuum.partialD μ (const (u j:ℂ))=0 from d_constant _ _,
        zero_mul,zero_add]
      change ev 0 (const (u j:ℂ)*D μ (scalarMode p))=_
      rw [map_mul,eval_const,actual_mode_jet_origin]
      simp only [mul_one,fullMomentum,Sum.elim_inl]
      ring
    · simp
  | inr I =>
    have H:coupled continuum (rootVacuum x) (.inr I) (rootWave a b p u j)=
        Gauge.bracket (diagonal (fun a=>const (-Complex.I*(x a I:ℂ)))) (rootWave a b p u j):=by
      simp [coupled,slotD,rootVacuum,pack]
    rw [H]
    ext c d
    change ev 0 (Gauge.bracket (diagonal (fun a=>const (-Complex.I*(x a I:ℂ))))
      (rootWave a b p u j) c d)=_
    rw [Gauge.bracket,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    simp only [rootWave,rootUnit,Matrix.single_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩:=h
      simp [actual_mode_origin,fullMomentum,displacement]
      push_cast
      ring
    · simp

def wedge10(u v:Cov10)(i j:Label):ℝ:=u i*v j-u j*v i

theorem actual_root_linear_curvature {N:ℕ}(x:Positions N)(a b:Fin N)(p:V4)(u:Cov10)(i j:Label):
    evColour 0 (tangentTensor continuum (rootVacuum x) (rootWave a b p u) i j)=
      (Complex.I*(wedge10 (fullMomentum x a b p) u i j:ℂ)) • rootUnit a b:=by
  unfold tangentTensor
  rw [map_sub,actual_coupled_root,actual_coupled_root,←sub_smul]
  congr 1
  unfold wedge10
  push_cast
  ring

#print axioms actual_wave_value
#print axioms actual_coupled_root
#print axioms actual_root_linear_curvature
end AdS5CFT4.Moduli.CoulombLongitudinal
