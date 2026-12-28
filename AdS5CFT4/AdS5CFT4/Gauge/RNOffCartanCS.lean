import AdS5CFT4.Gauge.RNOffCartanCurvature
/-! The homogeneous transverse off-Cartan electric channel has no
linear CS source: actual background and fluctuating two-forms share
one of the t,r axes. On every ordered set of four distinct coordinate
slots both matrix orders vanish before any internal trace or Pfaffian.
No Abelian shortcut is used and no finite-k conclusion follows. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Matrix
open AdS5CFT4.Gauge.SO6 (Ix)

theorem bg_support(bd:ℝ)(i j:Ix)(h:backgroundF bd i j≠0):
    (i=1∧j=0)∨(i=0∧j=1):=by
  unfold backgroundF at h
  split_ifs at h <;> tauto

theorem root_support(g b s t sd td:ℝ)(i j:Ix)(h:rootF g b s t sd td i j≠0):
    (i=1∧j=2)∨(i=2∧j=1)∨(i=0∧j=2)∨(i=2∧j=0):=by
  unfold rootF at h
  split_ifs at h <;> tauto

theorem actual_cross_zero(g b bd s t sd td:ℝ)(i j k l:Ix)
    (ik:i≠k)(il:i≠l)(jk:j≠k)(jl:j≠l):
    backgroundF bd i j*rootF g b s t sd td k l=0∧
      rootF g b s t sd td k l*backgroundF bd i j=0:=by
  by_cases B:backgroundF bd i j=0
  · simp [B]
  by_cases R:rootF g b s t sd td k l=0
  · simp [R]
  have H:=bg_support bd i j B
  have K:=root_support g b s t sd td k l R
  exfalso
  rcases H with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases K with ⟨k1,k2⟩|⟨k1,k2⟩|⟨k1,k2⟩|⟨k1,k2⟩ <;> simp_all
theorem actual_zero_CS(g b bd s t sd td:ℝ)(σ:Equiv.Perm Ix):
    backgroundF bd (σ 1) (σ 2)*rootF g b s t sd td (σ 3) (σ 4)=0∧
      rootF g b s t sd td (σ 3) (σ 4)*backgroundF bd (σ 1) (σ 2)=0:=
  actual_cross_zero g b bd s t sd td _ _ _ _
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
#print axioms actual_zero_CS
end AdS5CFT4.Gauge.RNOffCartan
