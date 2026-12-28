import AdS5CFT4.Perturbative.MagnonSupercharges

/-! # The graded length-changing coproduct on actual two-excitation amplitudes

The physical vacuum marker transported past the first excitation acquires
U=e^{ip/2}. Even before imposing separate scattering intertwiners, the
two odd cross terms vanish on *every* tensor amplitude, not merely on
product states. The two central charges therefore compose with U² and U⁻².
Exchange symmetry of the central character is a separate scattering input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
abbrev Ix:=Bool×Bool
abbrev Tensor:=Ix→Ix→ℂ
def read (v : State) (k : Ix) :=if k.1 then v.2 k.2 else v.1 k.2
def pack (f : Ix→ℂ) : State:=(fun i=>f (false,i),fun i=>f (true,i))
theorem read_pack (f : Ix→ℂ) (x : Ix) : read (pack f) x=f x:=by rcases x with ⟨_ | _,j⟩ <;>rfl

structure OddMap where
  coef : Ix→ℂ
  src : Ix→Ix
  flip : ∀ x,(src x).1= !x.1
def eval (L : OddMap) (f : Ix→ℂ) (x : Ix):=L.coef x*f (L.src x)
def bracket (L K : OddMap) (f : Ix→ℂ) (x : Ix):=eval L (eval K f) x+eval K (eval L f) x

def qmap (a b : ℂ) (i j : Bool) : OddMap where
  coef k:=if k.1 then a*δ k.2 i else b*sg i*sg j*δ k.2 (!j)
  src k:=(!k.1,if k.1 then j else !i)
  flip _:=rfl

def smap (c d : ℂ) (a i : Bool) : OddMap where
  coef k:=if k.1 then c*sg a*sg i*δ k.2 (!i) else d*δ k.2 a
  src k:=(!k.1,if k.1 then !a else i)
  flip _:=rfl

theorem qread (a b : ℂ) (i j : Bool) (v : State) (x : Ix) :
    read (Q a b i j v) x=eval (qmap a b i j) (read v) x:=by rcases x with ⟨_|_,k⟩ <;>rfl
theorem sread (c d : ℂ) (a i : Bool) (v : State) (x : Ix) :
    read (S c d a i v) x=eval (smap c d a i) (read v) x:=by rcases x with ⟨_|_,k⟩ <;>rfl

theorem qcenter (a b : ℂ) (f : Ix→ℂ) (x : Ix) :
    bracket (qmap a b false false) (qmap a b true true) f x=a*b*f x:=by
  have E:=congrArg (fun w=>read w x) (QQ a b false false true true (pack f))
  have R (u v : State) : read (u+v) x=read u x+read v x:=by rcases x with ⟨_|_,k⟩ <;>rfl
  have M (z : ℂ) (u : State) : read (mul z u) x=z*read u x:=by rcases x with ⟨_|_,k⟩ <;>rfl
  simp_rw [R,qread,M,read_pack] at E
  simp only [eval,qread,sread,read_pack] at E
  simpa [eps,sg,bracket,eval] using E
theorem scenter (c d : ℂ) (f : Ix→ℂ) (x : Ix) :
    bracket (smap c d false false) (smap c d true true) f x=c*d*f x:=by
  have E:=congrArg (fun w=>read w x) (SS c d false false true true (pack f))
  have R (u v : State) : read (u+v) x=read u x+read v x:=by rcases x with ⟨_|_,k⟩ <;>rfl
  have M (z : ℂ) (u : State) : read (mul z u) x=z*read u x:=by rcases x with ⟨_|_,k⟩ <;>rfl
  simp_rw [R,sread,M,read_pack] at E
  simp only [eval,qread,sread,read_pack] at E
  simpa [eps,sg,bracket,eval] using E

def braided (U : ℂ) (L R : OddMap) (f : Tensor) (x y : Ix) :=
  L.coef x*f (L.src x) y+U*sg x.1*R.coef y*f x (R.src y)

theorem graded_tensor (U : ℂ) (L R K H : OddMap) (f : Tensor) (x y : Ix) :
    braided U L R (braided U K H f) x y+braided U K H (braided U L R f) x y=
    bracket L K (fun z=>f z y) x+U^2*bracket R H (f x) y:=by
  have flip (i : Bool) : sg (!i)= -sg i:=by cases i <;>simp [sg]
  have sq : sg x.1^2=1:=by rcases x with ⟨_|_,k⟩ <;>simp [sg]
  simp only [braided,bracket,eval,L.flip x,K.flip x,flip]
  linear_combination U^2*(R.coef y*H.coef (R.src y)*f x (H.src (R.src y))+
    H.coef y*R.coef (H.src y)*f x (R.src (H.src y)))*sq

theorem dynamic_centers (a b c d A B C D U : ℂ) (f : Tensor) (x y : Ix) :
    let q:=fun i=>braided U (qmap a b i i) (qmap A B i i)
    let s:=fun i=>braided U⁻¹ (smap c d i i) (smap C D i i)
    q false (q true f) x y+q true (q false f) x y=(a*b+U^2*A*B)*f x y ∧
    s false (s true f) x y+s true (s false f) x y=(c*d+(U⁻¹)^2*C*D)*f x y:=by
  dsimp only;rw [graded_tensor,graded_tensor,qcenter,qcenter,scenter,scenter];constructor <;>ring

end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.dynamic_centers
