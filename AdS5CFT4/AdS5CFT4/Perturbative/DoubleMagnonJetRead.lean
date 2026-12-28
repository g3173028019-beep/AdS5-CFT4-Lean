import AdS5CFT4.Perturbative.DoubleMagnonJets

/-! # Independent second-order worldsheet equations of the two-magnon map

The body polynomials are now the actual jets of scalar observations.
Taking their difference proves the sphere wave equation using the same
two-pulse coefficient subsequently read from the induced metric. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real
set_option linter.unusedSimpArgs false

def proj (P Q C : ℝ) (u : Vec) :=P*u 0+Q*u 1+C*u 2
def rt (s v a b d T U : ℝ) :=
  let x:=sinh U;let y:=cosh U;let m:=sinh (v*T);let h:=cosh (v*T)
  let L:=proj (A a b (s*T)) (B a b (s*T)) d
  jquot ⟨L (N s v x y m h),L (Nt s v x y m h),L (Ntt s v x y m h)⟩
    ⟨D v y m,Dt v m h,Dtt v m h⟩
def rx (s v a b d T U : ℝ) :=
  let x:=sinh U;let y:=cosh U;let m:=sinh (v*T);let h:=cosh (v*T)
  let L:=proj (A a b (s*T)) (B a b (s*T)) d
  jquot ⟨L (N s v x y m h),L (Nx s v x y m),L (Nxx s v x y m)⟩
    ⟨D v y m,Dx v x y,Dxx v x y⟩

theorem time_num (s v d x y m h P Q : ℝ) :
    jnum s v d (konst x) (konst y) ⟨m,v*h,v^2*m⟩ ⟨h,v*m,v^2*h⟩
      ⟨P,s*Q,-s^2*P⟩ ⟨Q,-s*P,-s^2*Q⟩ =
    ⟨proj P Q d (N s v x y m h),proj P Q d (Nt s v x y m h),proj P Q d (Ntt s v x y m h)⟩:=by
  apply J.ext <;>simp [proj,jnum,jden,konst,plus,times,N,Nt,Ntt,D,Dt,Dtt] <;>ring

theorem space_num (s v d x y m h P Q : ℝ) :
    jnum s v d ⟨x,y,x⟩ ⟨y,x,y⟩ (konst m) (konst h) (konst P) (konst Q) =
    ⟨proj P Q d (N s v x y m h),proj P Q d (Nx s v x y m),proj P Q d (Nxx s v x y m)⟩:=by
  apply J.ext <;>simp [proj,jnum,jden,konst,plus,times,N,Nx,Nxx,D,Dx,Dxx] <;>ring

theorem time_den (v y m h : ℝ) :
    jden v (konst y) ⟨m,v*h,v^2*m⟩ =⟨D v y m,Dt v m h,Dtt v m h⟩:=by
  apply J.ext <;>simp [jden,konst,plus,times,D,Dt,Dtt] <;>ring
theorem space_den (v x y m : ℝ) :
    jden v ⟨y,x,y⟩ (konst m)=⟨D v y m,Dx v x y,Dxx v x y⟩:=by
  apply J.ext <;>simp [jden,konst,plus,times,D,Dx,Dxx] <;>ring
theorem rt_eval (s v a b d T U : ℝ) : tjet s v a b d U T=rt s v a b d T U:=by
  apply congrArg₂ jquot (time_num ..) (time_den ..)
theorem rx_eval (s v a b d T U : ℝ) : xjet2 s v a b d T U=rx s v a b d T U:=by
  unfold xjet2 rx
  simp only [js,jc,one_mul,one_pow];rw [space_num,space_den]

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.rt_eval
