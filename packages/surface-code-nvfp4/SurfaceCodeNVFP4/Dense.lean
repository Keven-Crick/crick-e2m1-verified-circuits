module
public import SurfaceCodeNVFP4.Codes
@[expose] public section
namespace SurfaceCodeNVFP4

def pad (r : List Int) := r ++ List.replicate ((32-r.length%32)%32) 0
def dense (c : Code) (w : Nat) := ((compileQEC c).flatMap (matrixRows w)).flatMap pad
def scales (c : Code) (w : Nat) := List.replicate ((dense c w).length / 16) (56 : Nat)

def Separated (u : Instr) := match u.op with
  | .both | .nor => u.i ≠ u.j
  | _ => True

theorem gen_sep (b d : Nat) (u : Formula) : ∀ v ∈ gen b d u, Separated v := by
  induction u generalizing d with
  | zero => simp [gen,Separated]
  | var i => simp only [gen]; split <;> simp [Separated]
  | inv u ih => rw [gen,List.forall_mem_append]; exact ⟨ih d,by simp [Separated]⟩
  | join f x y ix iy =>
    rw [gen,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨ix _,iy _⟩,by cases f <;> simp [Separated]⟩

theorem seq_sep (b d : Nat) (us : List Formula) : ∀ v ∈ block b d us, Separated v := by
  induction us generalizing d with
  | nil => simp [block]
  | cons x xs ih =>
    rw [block,List.forall_mem_append]
    exact ⟨gen_sep b d x,ih _⟩

theorem emitted_sep (c : Code) : ∀ u ∈ body c, Separated u := by
  rw [body,List.forall_mem_append,List.forall_mem_append]
  exact ⟨⟨by simp [delay,Separated],seq_sep _ _ _⟩,seq_sep _ _ _⟩

def Tern (v : Int) := v ∈ ([-2,0,2] : List Int)
def SafeRow (r : List Int) := ∀ v ∈ r, Tern v
def TapOK (f : Aff) := Tern f.a ∧ Tern f.b ∧ Tern f.c ∧ (f.i = f.j → Tern (f.a+f.b))
def Clean : Layer → Prop
  | .ff _ us => ∀ u ∈ us, Tern u.1 ∧ TapOK u.2
  | .head _ q k v => TapOK q ∧ TapOK k ∧ TapOK v

theorem clean (u : Instr) (hu : Separated u) : ∀ l ∈ emit u, Clean l := by
  rcases u with ⟨op,d,i,j⟩
  cases op <;> simp [Separated] at hu <;>
    simp only [emit,ff,List.map,List.forall_mem_cons,Clean,tap,TapOK,Tern] <;> simp_all <;> omega

theorem tapSafe (w : Nat) (f : Aff) (h : TapOK f) : SafeRow (rowOf w f) := by
  intro v hv
  rcases List.mem_append.mp hv with e|e
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    split <;> split
    · exact h.2.2.2 (by omega)
    · simpa using h.1
    · simpa using h.2.1
    · simp [Tern]
  have he := List.mem_singleton.mp e
  exact he.symm ▸ h.2.2.1

theorem rowSafe (w : Nat) (l : Layer) (hl : Clean l) :
    ∀ r ∈ matrixRows w l, SafeRow r := by
  cases l with
  | ff d us =>
    rw [matrixRows,List.forall_mem_append]
    constructor
    · intro r hr
      obtain ⟨u,h,rfl⟩ := List.mem_map.mp hr
      exact tapSafe _ _ (hl u h).2
    intro r hr
    rw [List.mem_singleton.mp hr]
    intro i hi
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hi
    exact (hl u h).1
  | head d q k v =>
    simp only [matrixRows,List.forall_mem_cons]
    exact ⟨tapSafe w q hl.1,tapSafe w k hl.2.1,tapSafe w v hl.2.2,by simp [SafeRow,Tern],by simp⟩

theorem dense_wf (c : Code) (w : Nat) (x : Int) (hx : x ∈ dense c w) :
    x ∈ ([-2,0,2] : List Int) := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,u⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp h with e|e
  · exact rowSafe w l (clean i (emitted_sep c i hi) l he) r u x e
  simp at e
  simp [e.2]

theorem aligned (rs : List (List Int)) : (rs.flatMap pad).length % 32 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rw [show (pad r).length = r.length + (32-r.length%32)%32 by simp [pad]]
    omega

theorem dense_roundtrip (c : Code) (w : Nat) :
    let ds := dense c w
    unpackAll (packAll ds) = ds ∧ (∀ u ∈ packAll ds, u < 256) ∧
    8*(scales c w).length = (packAll ds).length ∧ ∀ u ∈ scales c w, u = 56 := by
  have h : (dense c w).length % 32 = 0 := aligned _
  have hh : ∀ x ∈ dense c w, E2M1 x := by
    intro x hx
    have e := dense_wf c w x hx
    simp [E2M1] at *
    omega
  obtain ⟨k,a,b⟩ := pack_exact _ hh (by omega)
  exact ⟨a,k,by rw [scales,List.length_replicate]; omega,by simp [scales]⟩
end SurfaceCodeNVFP4
