module
import VerifiedRASP.Solution

open VerifiedRASP
namespace Example

-- Set channel 2 to the conjunction of the first two Boolean channels.
def both : CoreRASP 5 := [.set 2 .clip ⟨.pos,0,.pos,1,.neg⟩]
-- Return the value from channel 3 at the latest earlier match, defaulting to zero.
def lookup : CoreRASP 5 := [.set 4 .linear ⟨.off,0,.off,0,.off⟩, .select_last_where 4 2 3]
def program : CoreRASP 5 := both ++ lookup

theorem example_sound (x : Input 5) (h : magnitude 3 x) :
    run (nearest 7) (compile both ++ compile lookup) x = eval lookup (eval both x) := by
  rw [← (compile_append both lookup x).1,← (compile_append both lookup x).2]
  exact (automatic_certificate program x 3 (by decide) h).2 _ (monoFix nearest_formats.1 (by decide))

theorem addition_bf16 (a b : Bits) (L : Nat) :
    let y := run (nearest 7) (compile (arithmetic false)) (pairIn a b)
    unsigned a L + unsigned b L = digits y L + 2^L*y L 6 := by
  exact (compiled_addition a b L _ (monoFix nearest_formats.1 (by decide))).2
end Example
